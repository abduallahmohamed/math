#!/usr/bin/env python3
"""Hand-picked mutation testing of primerot.h.

    python3 mutation_test.py [--cc /opt/homebrew/opt/llvm/bin/clang]

Each mutant is one textual change to a copy of primerot.h (asserted to match exactly
once).  For each mutant the unit tests (test_primerot.c) and the Lean cross-check
(cross_check.c vs lean_crosscheck.txt) are compiled against the mutant and run:
  1. plain -O2;
  2. if it survives, again with -fsanitize=undefined (UB such as signed overflow
     then also counts as detection).
A mutant is KILLED if a build fails with an error, a test fails, or it times out.
Writes mutation_results.csv and prints a table.  Work dir: build/mut/.
"""
import argparse, csv, os, shutil, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))

MUTANTS = [
    ("qmul: sign flip in the i-component cross terms",
     "p.a*q.b + p.b*q.a + p.c*q.d - p.d*q.c,", "p.a*q.b + p.b*q.a - p.c*q.d + p.d*q.c,"),
    ("matrix: swap entries m01 and m10 (int64)",
     "int64_t aa = a*a, bb = b*b, cc = c*c, dd = d*d;\n    R.m[0][0] = aa + bb - cc - dd; R.m[0][1] = 2*(b*c - a*d);     R.m[0][2] = 2*(b*d + a*c);\n    R.m[1][0] = 2*(b*c + a*d);",
     "int64_t aa = a*a, bb = b*b, cc = c*c, dd = d*d;\n    R.m[0][0] = aa + bb - cc - dd; R.m[0][1] = 2*(b*c + a*d);     R.m[0][2] = 2*(b*d + a*c);\n    R.m[1][0] = 2*(b*c - a*d);"),
    ("matrix: sign flip in m12 (int64)",
     "R.m[1][2] = 2*(c*d - a*b);\n    R.m[2][0] = 2*(b*d - a*c);     R.m[2][1] = 2*(c*d + a*b);     R.m[2][2] = aa - bb - cc + dd;\n    R.N = aa + bb + cc + dd;\n    return R;\n}\n/* By bound",
     "R.m[1][2] = 2*(c*d + a*b);\n    R.m[2][0] = 2*(b*d - a*c);     R.m[2][1] = 2*(c*d + a*b);     R.m[2][2] = aa - bb - cc + dd;\n    R.N = aa + bb + cc + dd;\n    return R;\n}\n/* By bound"),
    ("matrix: sign flip in m20 (int128 matrix only)",
     "R.m[2][0] = 2*(b*d - a*c);     R.m[2][1] = 2*(c*d + a*b);     R.m[2][2] = aa - bb - cc + dd;\n    R.N = aa + bb + cc + dd;\n    return R;\n}\ntypedef struct { pr_i128 a",
     "R.m[2][0] = 2*(b*d + a*c);     R.m[2][1] = 2*(c*d + a*b);     R.m[2][2] = aa - bb - cc + dd;\n    R.N = aa + bb + cc + dd;\n    return R;\n}\ntypedef struct { pr_i128 a"),
    ("norm: c*c replaced by c*d",
     "PR_INLINE int64_t pr_quat_norm(pr_quat q) { return q.a*q.a + q.b*q.b + q.c*q.c + q.d*q.d; }",
     "PR_INLINE int64_t pr_quat_norm(pr_quat q) { return q.a*q.a + q.b*q.b + q.c*q.d + q.d*q.d; }"),
    ("checked mul (fast u128 path): off-by-one, > MAX becomes >= MAX",
     "} else if (np * nq > (unsigned __int128)INT64_MAX) return 0;",
     "} else if (np * nq >= (unsigned __int128)INT64_MAX) return 0;"),
    ("checked mul (fast u128 path): product-norm check dropped",
     "} else if (np * nq > (unsigned __int128)INT64_MAX) return 0;",
     "} else if (0) return 0;"),
    ("checked mul: small-component window widened 2^31 -> 2^32 (squares overflow)",
     "#define PR__SMALL31(x) ((uint64_t)(x) + ((uint64_t)1 << 31) < ((uint64_t)1 << 32))",
     "#define PR__SMALL31(x) ((uint64_t)(x) + ((uint64_t)1 << 32) < ((uint64_t)1 << 33))"),
    ("checked mul (int128 path): reject threshold 2^32 -> 2^30 (false rejections)",
     "const i128 lim = (i128)1 << 32;", "const i128 lim = (i128)1 << 30;"),
    ("checked mul (portable path): product-norm check dropped",
     "    if (!pr__dot_ok(4, r, r, &n)) return 0;   /* product norm must fit too */\n",
     "    (void)n;\n"),
    ("overflow helper: add overflow ignored (dropped carry)",
     "PR_INLINE int pr__add_ok(int64_t a, int64_t b, int64_t *r) { return !__builtin_add_overflow(a, b, r); }",
     "PR_INLINE int pr__add_ok(int64_t a, int64_t b, int64_t *r) { *r = (int64_t)((uint64_t)a + (uint64_t)b); return 1; }"),
    ("overflow helper: INT64_MIN guard in subtraction removed",
     "    if (b == INT64_MIN) return 0;\n    return pr__add_ok(a, -b, r);",
     "    return pr__add_ok(a, (int64_t)(0 - (uint64_t)b), r);"),
    ("checked apply: only 2 of 3 terms checked",
     "for (i = 0; i < 3; i++) if (!pr__dot_ok(3, R->m[i], v, &t[i])) return 0;",
     "for (i = 0; i < 3; i++) if (!pr__dot_ok(2, R->m[i], v, &t[i])) return 0;"),
    ("cube compose: sign taken from the wrong axis",
     "r.sign[i] = (int8_t)(a.sign[b.perm[i]] * b.sign[i]);", "r.sign[i] = (int8_t)(a.sign[i] * b.sign[i]);"),
    ("cube inverse: sign stored at the wrong index",
     "s.perm[r.perm[i]] = (uint8_t)i; s.sign[r.perm[i]] = r.sign[i];", "s.perm[r.perm[i]] = (uint8_t)i; s.sign[i] = r.sign[i];"),
    ("cube index table: one entry corrupted (row 1, column 2)",
     "    { 1, 0, 3, 2, 7,", "    { 1, 0, 2, 2, 7,"),
    ("cube array apply: parity dropped from the third sign",
     "out[3*i+(p2)] = ((par)*(s0)*(s1)) > 0 ? z : (T)-z;", "out[3*i+(p2)] = ((s0)*(s1)) > 0 ? z : (T)-z;"),
    ("approximation: full angle instead of half angle in cos",
     "c = cos(0.5 * angle);", "c = cos(angle);"),
    ("reduce: factor 2 never divided out (g <= 1 -> g <= 2)",
     "    if (g <= 1) return q;", "    if (g <= 2) return q;"),
    ("config: library int128 paths silently disabled",
     "#if defined(__SIZEOF_INT128__) && !defined(PR_NO_INT128)\n#define PR_HAVE_INT128 1",
     "#if 0\n#define PR_HAVE_INT128 1"),
]


def run(cmd, cwd, timeout=300):
    try:
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return "timeout", ""


def attempt(d, cc, extra):
    """returns (killed?, by)"""
    flags = ["-std=c99", "-O2", "-w", *extra]
    for src, exe in (("test_primerot.c", "t"), ("cross_check.c", "x")):
        rc, out = run([cc, *flags, src, "-o", exe, "-lm"], d)
        if rc != 0:
            return True, f"build error ({src})"
    rc, out = run(["./t"], d)
    if rc != 0:
        n = sum(1 for l in out.splitlines() if l.startswith("FAIL"))
        return True, "unit tests" + (f" ({n} failing checks)" if n else f" (rc {rc})")
    rc, out = run(["./x", os.path.join(HERE, "lean_crosscheck.txt"), os.path.join(HERE, "crosscheck_corpus.txt")], d)
    if rc != 0:
        return True, "Lean cross-check"
    return False, ""


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--cc", default="/opt/homebrew/opt/llvm/bin/clang")
    a = ap.parse_args()
    src = open(os.path.join(HERE, "primerot.h")).read()
    base = os.path.join(HERE, "build", "mut"); os.makedirs(base, exist_ok=True)
    rows = []
    for i, (desc, old, new) in enumerate(MUTANTS, 1):
        assert src.count(old) == 1, f"mutant {i} pattern matches {src.count(old)} times: {desc}"
        d = os.path.join(base, f"m{i:02d}"); shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
        open(os.path.join(d, "primerot.h"), "w").write(src.replace(old, new))
        for f in ("test_primerot.c", "cross_check.c"): shutil.copy(os.path.join(HERE, f), d)
        killed, by = attempt(d, a.cc, [])
        how = "plain -O2"
        if not killed:
            killed, by = attempt(d, a.cc, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
            how = "-O2 + UBSan"
        rows.append((i, desc, "KILLED" if killed else "survived", by if killed else "-", how if killed else "-"))
        print(f"{i:2d} {'KILLED  ' if killed else 'SURVIVED'} {desc}  [{by} {how if killed else ''}]", flush=True)
    with open(os.path.join(HERE, "mutation_results.csv"), "w", newline="") as f:
        w = csv.writer(f); w.writerow(["id", "mutant", "result", "killed_by", "build"]); w.writerows(rows)
    k = sum(r[2] == "KILLED" for r in rows)
    print(f"mutation score: {k}/{len(rows)} killed")


if __name__ == "__main__":
    main()
