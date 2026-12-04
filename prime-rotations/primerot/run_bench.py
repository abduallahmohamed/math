#!/usr/bin/env python3
"""Build, test, cross-check, benchmark and aggregate.

    python3 run_bench.py [--procs 10] [--cc CC] [--configs O2] [--no-werror] [--out DIR]

1. Builds and runs test_primerot.c, altreps_primerot.c (test mode) and cross_check.c
   (against lean_crosscheck.txt / crosscheck_corpus.txt); aborts if anything fails.
2. Records machine state (uname, CPU, load average, top CPU processes) before and
   after the benchmark in <out>/bench_env.txt.
3. Builds bench_primerot.c for each config and runs it --procs times as separate
   processes.  Process i passes offset i, which rotates the kernel order inside each
   group, so no kernel always runs first/last.  Configs are interleaved.
4. Writes into <out> (default: this directory)
     bench_results.csv  one row per (config, process, benchmark): within-process
                        median / mean / std / min over the REPS timed runs.
     bench_summary.csv  per (config, benchmark), across processes: median of the
                        process medians, its 95% CI (percentile bootstrap over the
                        process medians, 10,000 resamples, seed 1), min of mins,
                        mean of means, std of medians, median within-process std.
     paired_ratios.csv  per comparison: per-process ratio baseline/candidate (both
                        from the same process), median ratio, 95% percentile
                        bootstrap CI over the per-process ratios, CI excludes 1.0?
     bench_tables.md    the markdown tables printed at the end.
The latency group contains a clock calibration row (dependent 64-bit multiply chain,
3-cycle latency on Apple M-series and current x86): effective GHz ~= 3 / ns.
Binaries go to ./build/.  Standard library only; runs on macOS and Linux.
"""
import argparse, csv, io, os, platform, random, shutil, statistics as st, subprocess, sys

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
# v1.2: other exact / reproducible representations
for s in ("L1_2K", "1M"):
    PAIRS.append(("rational-matrix apply vs int-quaternion apply", "apply", "f_intquat_int64", "g_ratmat_int64", s))
    PAIRS.append(("Q1.30 fixed apply vs int-quaternion apply", "apply", "f_intquat_int64", "h_fixedq130_matrix_int32", s))
    PAIRS.append(("Q1.30 fixed apply vs float matrix", "apply", "a_float_matrix", "h_fixedq130_matrix_int32", s))
    PAIRS.append(("Q1.30 fixed apply vs double matrix", "apply", "a_double_matrix", "h_fixedq130_matrix_int32", s))
for s in ("L1_256", "large_1M"):
    PAIRS.append(("rational-matrix compose vs int64 qmul", "compose", "int64_qmul", "ratmat", s))
    PAIRS.append(("rational-matrix compose (checked) vs int64 qmul (checked)", "compose", "int64_qmul_checked", "ratmat_checked", s))
    PAIRS.append(("rational-matrix compose + gcd reduce vs int64 qmul", "compose", "int64_qmul", "ratmat_gcd_reduced", s))
    PAIRS.append(("rational-matrix compose vs double matrix", "compose", "double_matrix", "ratmat", s))
    PAIRS.append(("Q1.30 fixed qmul vs int64 qmul", "compose", "int64_qmul", "fixedq130_qmul", s))
    PAIRS.append(("Q1.30 fixed qmul vs double quaternion", "compose", "double_quat", "fixedq130_qmul", s))
PAIRS.append(("rational-matrix chain vs int64 qmul chain", "latency", "int64_qmul", "ratmat", "chain_4080"))
PAIRS.append(("rational-matrix chain (checked) vs int64 qmul chain (checked)", "latency", "int64_qmul_checked", "ratmat_checked", "chain_4080"))
PAIRS.append(("Q1.30 fixed chain vs int64 qmul chain", "latency", "int64_qmul", "fixedq130_qmul", "chain_4080"))
PAIRS.append(("Q1.30 fixed chain vs double quaternion chain", "latency", "double_quat", "fixedq130_qmul", "chain_4080"))


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, text=True, capture_output=True, cwd=HERE, **kw)


def boot_ci(xs, rng):
    n = len(xs)
    meds = sorted(st.median(rng.choices(xs, k=n)) for _ in range(NBOOT))
    return meds[int(0.025 * NBOOT)], meds[int(0.975 * NBOOT) - 1]


def cmd_out(cmd):
    try:
        return subprocess.run(cmd, text=True, capture_output=True).stdout.strip()
    except OSError:
        return "(unavailable)"


def machine_state(tag):
    up = cmd_out(["uptime"])
    if platform.system() == "Darwin":
        ps = cmd_out(["ps", "-Ao", "pid,pcpu,etime,comm", "-r"]).splitlines()[:9]
    else:
        ps = cmd_out(["ps", "-eo", "pid,pcpu,etime,comm", "--sort=-pcpu"]).splitlines()[:9]
    return f"[{tag}] {up}\n" + "\n".join("    " + l for l in ps) + "\n"


def cpu_name():
    if platform.system() == "Darwin":
        return cmd_out(["sysctl", "-n", "machdep.cpu.brand_string"])
    try:
        for l in open("/proc/cpuinfo"):
            if l.lower().startswith(("model name", "cpu model")):
                return l.split(":", 1)[1].strip()
    except OSError:
        pass
    return cmd_out(["lscpu"]).splitlines()[0] if shutil.which("lscpu") else platform.processor()


def default_cc():
    for c in ("/opt/homebrew/opt/llvm/bin/clang", "clang", "cc", "gcc"):
        if os.path.isabs(c) and os.path.exists(c) or not os.path.isabs(c) and shutil.which(c):
            return c
    return "cc"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=10)
    ap.add_argument("--cc", default=default_cc())
    ap.add_argument("--configs", default="O2")
    ap.add_argument("--no-werror", action="store_true", help="do not pass -Werror (other compilers/versions)")
    ap.add_argument("--out", default=HERE, help="directory for CSV/markdown outputs")
    a = ap.parse_args()
    cfgs = a.configs.split(",")
    out = os.path.abspath(a.out); os.makedirs(out, exist_ok=True)
    os.makedirs(os.path.join(HERE, "build"), exist_ok=True)
    W = ["-std=c99", "-Wall", "-Wextra"] + ([] if a.no_werror else ["-Werror"])
    print(f"compiler: {a.cc}: {cmd_out([a.cc, '--version']).splitlines()[0]}", file=sys.stderr)

    sh([a.cc, *W, "-O2", "test_primerot.c", "-o", "build/test", "-lm"])
    t = subprocess.run(["build/test"], cwd=HERE, text=True, capture_output=True)
    print(t.stdout.strip().splitlines()[-2], file=sys.stderr)
    if t.returncode != 0:
        print(t.stdout); sys.exit("tests failed; not benchmarking")
    sh([a.cc, *W, "-O2", "altreps_primerot.c", "-o", "build/altreps", "-lm"])
    t = subprocess.run(["build/altreps", "test"], cwd=HERE, text=True, capture_output=True)
    print(t.stdout.strip(), file=sys.stderr)
    if t.returncode != 0:
        sys.exit("alt_reps tests failed; not benchmarking")
    sh([a.cc, *W, "-O2", "cross_check.c", "-o", "build/cross_check", "-lm"])
    x = subprocess.run(["build/cross_check", "lean_crosscheck.txt", "crosscheck_corpus.txt"], cwd=HERE, text=True, capture_output=True)
    print(x.stdout.strip(), file=sys.stderr)
    if x.returncode != 0:
        sys.exit("cross-check failed; not benchmarking")

    for c in cfgs:
        sh([a.cc, *W, *CONFIGS[c], "bench_primerot.c", "-o", f"build/bench_{c}", "-lm"])

    env = f"{platform.platform()} | {platform.machine()} | CPU: {cpu_name()} | cores: {os.cpu_count()}\n"
    env += f"compiler: {a.cc}: {cmd_out([a.cc, '--version']).splitlines()[0]}\n"
    env += machine_state("before")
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
    with open(os.path.join(out, "bench_env.txt"), "w") as f:
        f.write(env)
    print(env, file=sys.stderr)

    keys = ["opt", "process", "group", "method", "setting", "ops_per_run", "ns_median", "ns_mean", "ns_std", "ns_min"]
    with open(os.path.join(out, "bench_results.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=keys); w.writeheader()
        for d in rows: w.writerow({k: d[k] for k in keys})

    order, groups = [], {}
    for d in rows:
        k = (d["opt"], d["group"], d["method"], d["setting"])
        if k not in groups: groups[k] = []; order.append(k)
        groups[k].append(d)
    rng = random.Random(1)
    summ = {}
    with open(os.path.join(out, "bench_summary.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["opt", "group", "method", "setting", "procs", "median_of_medians", "ci95_lo", "ci95_hi",
                    "min_of_mins", "mean_of_means", "std_of_medians", "median_within_process_std"])
        for k in order:
            g = groups[k]
            med = [float(x["ns_median"]) for x in g]
            lo, hi = boot_ci(med, rng)
            s = (st.median(med), lo, hi, min(float(x["ns_min"]) for x in g), st.mean(float(x["ns_mean"]) for x in g),
                 st.stdev(med) if len(med) > 1 else 0.0, st.median(float(x["ns_std"]) for x in g))
            summ[k] = s
            w.writerow([*k, len(g), *(f"{v:.4f}" for v in s)])

    by = {(d["opt"], d["process"], d["group"], d["method"], d["setting"]): float(d["ns_median"]) for d in rows}
    procs = sorted({d["process"] for d in rows})
    pr = []
    with open(os.path.join(out, "paired_ratios.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["opt", "comparison", "group", "baseline", "candidate", "setting", "procs", "median_ratio",
                    "ci95_lo", "ci95_hi", "ci_excludes_1", "per_process_ratios"])
        for c in cfgs:
            for (lab, g, base, cand, s) in PAIRS:
                if (c, procs[0], g, base, s) not in by or (c, procs[0], g, cand, s) not in by:
                    continue
                rs = [by[(c, p, g, base, s)] / by[(c, p, g, cand, s)] for p in procs]
                lo, hi = boot_ci(rs, rng)
                ex = "yes" if (lo > 1 or hi < 1) else "no"
                pr.append((c, lab, s, st.median(rs), lo, hi, ex))
                w.writerow([c, lab, g, base, cand, s, len(rs), f"{st.median(rs):.4f}", f"{lo:.4f}", f"{hi:.4f}", ex,
                            " ".join(f"{r:.4f}" for r in rs)])

    lines = []
    P = lines.append
    P(f"Machine: {env.splitlines()[0]}\n")
    for c in cfgs:
        k = (c, "latency", "calib_int64_mul_chain", "chain_4080")
        if k in summ:
            P(f"Clock calibration ({c}): {summ[k][0]:.3f} ns per dependent 64-bit multiply -> ~{3 / summ[k][0]:.2f} GHz effective (assuming 3-cycle MUL latency)\n")
    seen = []
    for k in order:
        if (k[1], k[2], k[3]) not in seen: seen.append((k[1], k[2], k[3]))
    for grp in ("apply", "compose", "latency"):
        sets = []
        for g in seen:
            if g[0] == grp and g[2] not in sets: sets.append(g[2])
        for sset in sets:
            P(f"\n#### {grp} / {sset}\n")
            P("| method | " + " | ".join(f"{c}: median [95% CI] (min)" for c in cfgs) + " |")
            P("|---|" + "---|" * len(cfgs))
            for g in seen:
                if g[0] == grp and g[2] == sset:
                    cells = []
                    for c in cfgs:
                        m, lo, hi, mn = summ[(c, *g)][:4]
                        cells.append(f"{m:.3f} [{lo:.3f}, {hi:.3f}] ({mn:.3f})")
                    P(f"| {g[1]} | " + " | ".join(cells) + " |")
    P("\n#### paired ratios (baseline / candidate; > 1 means candidate faster)\n")
    P("| opt | comparison | setting | median ratio [95% CI] | CI excludes 1 |")
    P("|---|---|---|---|---|")
    for (c, lab, s, m, lo, hi, ex) in pr:
        P(f"| {c} | {lab} | {s} | {m:.3f} [{lo:.3f}, {hi:.3f}] | {ex} |")
    text = "\n".join(lines) + "\n"
    with open(os.path.join(out, "bench_tables.md"), "w") as f:
        f.write(text)
    print(text)


if __name__ == "__main__":
    main()
