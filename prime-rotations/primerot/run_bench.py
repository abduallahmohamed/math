#!/usr/bin/env python3
"""Build, test, cross-check, benchmark and aggregate.

    python3 run_bench.py [--procs 10] [--cc /opt/homebrew/opt/llvm/bin/clang] [--configs O2]

1. Builds and runs test_primerot.c and cross_check.c (against lean_crosscheck.txt);
   aborts if anything fails.
2. Records machine state (uptime / load average, top CPU processes) before and
   after the benchmark in bench_env.txt.
3. Builds bench_primerot.c for each config and runs it --procs times as separate
   processes.  Process i passes offset i, which rotates the kernel order inside
   each group, so no kernel always runs first/last.  Configs are interleaved.
4. Writes
     bench_results.csv  one row per (config, process, benchmark): within-process
                        median / mean / std / min over the REPS timed runs.
     bench_summary.csv  per (config, benchmark), across processes: median of the
                        process medians, its 95% CI (percentile bootstrap over the
                        process medians, 10,000 resamples, seed 1), min of mins,
                        mean of means, std of medians, median within-process std.
     paired_ratios.csv  per comparison: per-process ratio baseline/candidate (both
                        from the same process), median ratio, 95% percentile
                        bootstrap CI over the per-process ratios, and whether the
                        CI excludes 1.0.
5. Prints markdown tables (used for RESULTS.md).
Binaries go to ./build/.  Standard library only.
"""
import argparse, csv, io, os, random, statistics as st, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
CONFIGS = {"O2": ["-O2"], "O3native": ["-O3", "-mcpu=native"]}
NBOOT = 10000

# (label, group, baseline method, candidate method, setting)
PAIRS = []
for s in ("L1_2K", "1M"):
    for cand, cl in (("e_cube_array_int32", "int32"), ("d_cube_array_float", "float"), ("d_cube_array_double", "double")):
        PAIRS.append((f"octahedral array apply {cl} vs float matrix", "apply", "a_float_matrix", cand, s))
        PAIRS.append((f"octahedral array apply {cl} vs double matrix", "apply", "a_double_matrix", cand, s))
for s in ("L1_2K", "1M"):
    PAIRS.append(("octahedral generic apply float vs float matrix", "apply", "a_float_matrix", "d_cube_generic_float", s))
for s in ("L1_256", "large_1M"):
    PAIRS.append(("octahedral index compose vs double quaternion", "compose", "double_quat", "cube_index_table", s))
    PAIRS.append(("octahedral index compose vs double matrix", "compose", "double_matrix", "cube_index_table", s))
PAIRS.append(("int64 qmul chain vs double quaternion chain", "latency", "double_quat", "int64_qmul", "chain_4080"))
PAIRS.append(("octahedral index chain vs double matrix chain", "latency", "double_matrix", "cube_index_table", "chain_4080"))
for s in ("L1_2K", "1M"):
    PAIRS.append(("int64 apply vs double matrix apply", "apply", "a_double_matrix", "f_intquat_int64", s))


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, text=True, capture_output=True, cwd=HERE, **kw)


def boot_ci(xs, rng):
    n = len(xs)
    meds = sorted(st.median(rng.choices(xs, k=n)) for _ in range(NBOOT))
    return meds[int(0.025 * NBOOT)], meds[int(0.975 * NBOOT) - 1]


def machine_state(tag):
    up = subprocess.run(["uptime"], text=True, capture_output=True).stdout.strip()
    ps = subprocess.run(["ps", "-Ao", "pid,pcpu,etime,comm", "-r"], text=True, capture_output=True).stdout.splitlines()[:9]
    return f"[{tag}] {up}\n" + "\n".join("    " + l for l in ps) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=10)
    ap.add_argument("--cc", default="/opt/homebrew/opt/llvm/bin/clang")
    ap.add_argument("--configs", default="O2")
    a = ap.parse_args()
    cfgs = a.configs.split(",")
    os.makedirs(os.path.join(HERE, "build"), exist_ok=True)
    W = ["-std=c99", "-Wall", "-Wextra", "-Werror"]

    sh([a.cc, *W, "-O2", "test_primerot.c", "-o", "build/test", "-lm"])
    t = subprocess.run(["build/test"], cwd=HERE, text=True, capture_output=True)
    print(t.stdout.strip().splitlines()[-2], file=sys.stderr)
    if t.returncode != 0:
        print(t.stdout); sys.exit("tests failed; not benchmarking")
    sh([a.cc, *W, "-O2", "cross_check.c", "-o", "build/cross_check", "-lm"])
    x = subprocess.run(["build/cross_check", "lean_crosscheck.txt"], cwd=HERE, text=True, capture_output=True)
    print(x.stdout.strip(), file=sys.stderr)
    if x.returncode != 0:
        sys.exit("cross-check failed; not benchmarking")

    for c in cfgs:
        sh([a.cc, *W, *CONFIGS[c], "bench_primerot.c", "-o", f"build/bench_{c}", "-lm"])

    env = machine_state("before")
    rows = []
    for p in range(a.procs):
        for c in cfgs:
            r = sh([f"build/bench_{c}", str(p)])
            if p == 0:
                print(f"[{c}] " + r.stderr.strip().replace("\n", f"\n[{c}] "), file=sys.stderr)
            for d in csv.DictReader(io.StringIO(r.stdout)):
                d.update(opt=c, process=p + 1)
                rows.append(d)
            print(f"process {p + 1}/{a.procs} {c} done", file=sys.stderr)
    env += machine_state("after")
    with open(os.path.join(HERE, "bench_env.txt"), "w") as f:
        f.write(env)
    print(env, file=sys.stderr)

    keys = ["opt", "process", "group", "method", "setting", "ops_per_run", "ns_median", "ns_mean", "ns_std", "ns_min"]
    with open(os.path.join(HERE, "bench_results.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=keys); w.writeheader()
        for d in rows: w.writerow({k: d[k] for k in keys})

    order, groups = [], {}
    for d in rows:
        k = (d["opt"], d["group"], d["method"], d["setting"])
        if k not in groups: groups[k] = []; order.append(k)
        groups[k].append(d)
    # canonical order: as in process 1 with offset 0 (sorted by first appearance there)
    first = [k for k in order]
    rng = random.Random(1)
    summ = {}
    with open(os.path.join(HERE, "bench_summary.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["opt", "group", "method", "setting", "procs", "median_of_medians", "ci95_lo", "ci95_hi",
                    "min_of_mins", "mean_of_means", "std_of_medians", "median_within_process_std"])
        for k in first:
            g = groups[k]
            med = [float(x["ns_median"]) for x in g]
            lo, hi = boot_ci(med, rng)
            s = (st.median(med), lo, hi, min(float(x["ns_min"]) for x in g), st.mean(float(x["ns_mean"]) for x in g),
                 st.stdev(med) if len(med) > 1 else 0.0, st.median(float(x["ns_std"]) for x in g))
            summ[k] = s
            w.writerow([*k, len(g), *(f"{v:.4f}" for v in s)])

    # paired ratios
    by = {(d["opt"], d["process"], d["group"], d["method"], d["setting"]): float(d["ns_median"]) for d in rows}
    procs = sorted({d["process"] for d in rows})
    pr = []
    with open(os.path.join(HERE, "paired_ratios.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["opt", "comparison", "group", "baseline", "candidate", "setting", "procs", "median_ratio",
                    "ci95_lo", "ci95_hi", "ci_excludes_1", "per_process_ratios"])
        for c in cfgs:
            for (lab, g, base, cand, s) in PAIRS:
                rs = [by[(c, p, g, base, s)] / by[(c, p, g, cand, s)] for p in procs]
                lo, hi = boot_ci(rs, rng)
                ex = "yes" if (lo > 1 or hi < 1) else "no"
                pr.append((c, lab, s, st.median(rs), lo, hi, ex))
                w.writerow([c, lab, g, base, cand, s, len(rs), f"{st.median(rs):.4f}", f"{lo:.4f}", f"{hi:.4f}", ex,
                            " ".join(f"{r:.4f}" for r in rs)])

    # markdown
    seen = []
    for k in first:
        if (k[1], k[2], k[3]) not in seen: seen.append((k[1], k[2], k[3]))
    for grp in ("apply", "compose", "latency"):
        sets = []
        for g in seen:
            if g[0] == grp and g[2] not in sets: sets.append(g[2])
        for sset in sets:
            print(f"\n#### {grp} / {sset}\n")
            print("| method | " + " | ".join(f"{c}: median [95% CI] (min)" for c in cfgs) + " |")
            print("|---|" + "---|" * len(cfgs))
            for g in seen:
                if g[0] == grp and g[2] == sset:
                    cells = []
                    for c in cfgs:
                        m, lo, hi, mn = summ[(c, *g)][:4]
                        cells.append(f"{m:.3f} [{lo:.3f}, {hi:.3f}] ({mn:.3f})")
                    print(f"| {g[1]} | " + " | ".join(cells) + " |")
    print("\n#### paired ratios (baseline / candidate; > 1 means candidate faster)\n")
    print("| opt | comparison | setting | median ratio [95% CI] | CI excludes 1 |")
    print("|---|---|---|---|---|")
    for (c, lab, s, m, lo, hi, ex) in pr:
        print(f"| {c} | {lab} | {s} | {m:.3f} [{lo:.3f}, {hi:.3f}] | {ex} |")


if __name__ == "__main__":
    main()
