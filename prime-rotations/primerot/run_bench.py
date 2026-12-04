#!/usr/bin/env python3
"""Build, test, benchmark and aggregate.

    python3 run_bench.py [--procs 5] [--cc /opt/homebrew/opt/llvm/bin/clang] [--configs O2,O3native]

1. Builds and runs test_primerot.c; aborts if any test fails.
2. Builds bench_primerot.c for each config and runs it --procs times as separate
   processes, interleaving configs (O2, O3native, O2, ...) so slow drift on the
   machine affects both alike.
3. Writes
     bench_results.csv  one row per (config, process, benchmark): within-process
                        median / mean / std / min over the REPS timed runs.
     bench_summary.csv  one row per (config, benchmark): across processes,
                        median of medians, std of medians, min of mins, and the
                        median within-process std.
4. Prints markdown tables (used for RESULTS.md).
Binaries go to ./build/.  Standard library only.
"""
import argparse, csv, io, os, statistics as st, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
CONFIGS = {"O2": ["-O2"], "O3native": ["-O3", "-mcpu=native"]}


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, text=True, capture_output=True, cwd=HERE, **kw)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=5)
    ap.add_argument("--cc", default="/opt/homebrew/opt/llvm/bin/clang")
    ap.add_argument("--configs", default="O2,O3native")
    a = ap.parse_args()
    cfgs = a.configs.split(",")
    os.makedirs(os.path.join(HERE, "build"), exist_ok=True)

    sh([a.cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "test_primerot.c", "-o", "build/test", "-lm"])
    t = subprocess.run(["build/test"], cwd=HERE, text=True, capture_output=True)
    print(t.stdout.strip().splitlines()[-2], "|", t.stdout.strip().splitlines()[-1], file=sys.stderr)
    if t.returncode != 0:
        print(t.stdout); sys.exit("tests failed; not benchmarking")

    for c in cfgs:
        sh([a.cc, "-std=c99", *CONFIGS[c], "-Wall", "-Wextra", "-Werror", "bench_primerot.c", "-o", f"build/bench_{c}", "-lm"])

    rows = []
    for p in range(a.procs):
        for c in cfgs:
            r = sh([f"build/bench_{c}"])
            if p == 0:
                print(f"[{c}] " + r.stderr.strip().replace("\n", f"\n[{c}] "), file=sys.stderr)
            for d in csv.DictReader(io.StringIO(r.stdout)):
                d.update(opt=c, process=p + 1)
                rows.append(d)
            print(f"process {p + 1}/{a.procs} {c} done", file=sys.stderr)

    keys = ["opt", "process", "group", "method", "setting", "ops_per_run", "ns_median", "ns_mean", "ns_std", "ns_min"]
    with open(os.path.join(HERE, "bench_results.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=keys); w.writeheader()
        for d in rows: w.writerow({k: d[k] for k in keys})

    order, groups = [], {}
    for d in rows:
        k = (d["opt"], d["group"], d["method"], d["setting"])
        if k not in groups: groups[k] = []; order.append(k)
        groups[k].append(d)
    summ = {}
    with open(os.path.join(HERE, "bench_summary.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["opt", "group", "method", "setting", "procs", "median_of_medians", "std_of_medians",
                    "min_of_mins", "mean_of_means", "median_within_process_std"])
        for k in order:
            g = groups[k]
            med = [float(x["ns_median"]) for x in g]
            s = (st.median(med), st.stdev(med) if len(med) > 1 else 0.0, min(float(x["ns_min"]) for x in g),
                 st.mean(float(x["ns_mean"]) for x in g), st.median(float(x["ns_std"]) for x in g))
            summ[k] = s
            w.writerow([*k, len(g), *(f"{v:.4f}" for v in s)])

    # markdown
    def cell(k):
        if k not in summ: return "-"
        m, sd, mn, mean, wsd = summ[k]
        return f"{m:.3f} ± {sd:.3f} (min {mn:.3f}; mean {mean:.3f}, in-proc sd {wsd:.3f})"
    seen = []
    for k in order:
        gk = (k[1], k[2], k[3])
        if gk not in seen: seen.append(gk)
    for grp in ("apply", "compose", "latency"):
        sets = []
        for g in seen:
            if g[0] == grp and g[2] not in sets: sets.append(g[2])
        for sset in sets:
            print(f"\n#### {grp} / {sset}\n")
            print("| method | " + " | ".join(cfgs) + " |")
            print("|---|" + "---|" * len(cfgs))
            for g in seen:
                if g[0] == grp and g[2] == sset:
                    print(f"| {g[1]} | " + " | ".join(cell((c, *g)) for c in cfgs) + " |")


if __name__ == "__main__":
    main()
