# primerot v1.2 — differential testing, coverage, mutation testing, comparison representations, cross-platform CI

> **Note on the octahedral index table.** Composing the 24 cube rotations through the group's 24×24 Cayley table is a long-established technique (Rubik's-cube solvers such as Kociemba's two-phase solver and min2phase, voxel engines, GAP, the `cube-rotations` crate). Its speed over general rotation products is the expected space-for-time trade-off on a finite group, not a contribution of this library. The fair same-group comparison is table versus signed-permutation struct: 4.2–4.4× in throughput and 2.6× in latency.

This file has two parts:
- **v1.2 sections** (this part): new work, and a fresh, clock-calibrated -O2 benchmark run on the same Apple M3, produced on 2026-12-04 by `python3 run_bench.py --procs 10`.
- **The complete v1.1 report**, archived unchanged at the end. Its CSVs are in `v1.1/`. Its absolute timings were measured at a reduced clock; see "Clock" below. Its paired ratios are the comparable quantity.

## Files

| file | purpose |
|---|---|
| `primerot.h` | the library. New in v1.2: build switches `PR_NO_BUILTINS` / `PR_NO_INT128` to force the portable code paths, `PR_HAVE_INT128`, `pr_quat_norm_i128`, `pr_quat_matrix_i128` |
| `alt_reps.h` | **new**: comparison representations, not library API. (a) rational 3×3 matrix with a common denominator; (b) Q1.30 fixed-point quaternion |
| `test_primerot.c` | unit tests (784,089 checks) |
| `altreps_primerot.c` | **new**: tests (442,850 checks), drift and overflow experiments for `alt_reps.h` |
| `gen_corpus.py` | **new**: deterministic differential-testing corpus (seed 20261204) and Python big-integer oracle |
| `crosscheck_corpus.txt`, `lean_crosscheck.txt` | corpus inputs (20,760 cases) and the Lean `#eval` output for them |
| `../lean/PrimeRotations/CrossCheck.lean` | reads the corpus at `#eval` time and prints `rotInt` / `qnorm` / `qmul` / `ℍ[ℤ]` results; not imported by the library root |
| `cross_check.c` | C vs Lean, byte for byte, int64-checked and `__int128` paths |
| `coverage.sh` | **new**: clang source-based coverage of `primerot.h` |
| `mutation_test.py` | **new**: 20 hand-picked mutants of `primerot.h` |
| `drift_exact_check.py` | **new**: exact (big-integer) validation of the drift reference |
| `bench_primerot.c`, `run_bench.py` | benchmark and driver. New: alt-rep rows, a clock-calibration row, Linux support, `--no-werror`, `--out`, `bench_tables.md` |
| `storage_primerot.c` | storage vs. error, now with rational-matrix and Q1.30 columns |
| `/.github/workflows/bench.yml` (repo root) | **new**: manual cross-platform CI (ubuntu-24.04 x86-64 and ubuntu-24.04-arm ARM64) |
| CSVs | `bench_results.csv`, `bench_summary.csv`, `paired_ratios.csv`, `storage_results.csv`, `drift_results.csv`, `overflow_results.csv`, `mutation_results.csv`, `bench_env.txt`, `bench_tables.md` |

## Machine state and clock

- **Before timing:** no stray processes, no Lean or lake processes, nothing above 18% CPU (WindowServer about 15–18%, Screen Sharing about 10%). Low Power Mode off, AC power.
- **Load average:** 1.69 before the run and 1.98 after.

```
macOS-26.5.1-arm64-arm-64bit-Mach-O | arm64 | CPU: Apple M3 | cores: 8
compiler: /opt/homebrew/opt/llvm/bin/clang: Homebrew clang version 19.1.6
[before] 1:13  up 86 days,  7:23, 2 users, load averages: 1.69 1.92 2.26
    PID  %CPU     ELAPSED COMM
    40233  17.0 02-08:39:01 /System/Library/PrivateFrameworks/XprotectFramework.framework/Versions/A/XPCServices/XprotectService.xpc/Contents/MacOS/XprotectService
      647  15.4 86-06:59:49 /System/Library/PrivateFrameworks/SkyLight.framework/Resources/WindowServer
    92377   9.8 64-16:43:12 /System/Applications/Utilities/Screen Sharing.app/Contents/MacOS/Screen Sharing
      669   3.9 86-06:59:48 /usr/sbin/coreaudiod
      743   2.0 86-06:59:46 /usr/libexec/syspolicyd
    50837   1.7    16:28:40 /System/Library/Frameworks/WebKit.framework/Versions/A/XPCServices/com.apple.WebKit.WebContent.xpc/Contents/MacOS/com.apple.WebKit.WebContent
    70208   1.1 09-16:55:21 /System/Library/Frameworks/WebKit.framework/Versions/A/XPCServices/com.apple.WebKit.GPU.xpc/Contents/MacOS/com.apple.WebKit.GPU
    50221   0.9    17:43:47 /System/Library/Frameworks/WebKit.framework/Versions/A/XPCServices/com.apple.WebKit.WebContent.xpc/Contents/MacOS/com.apple.WebKit.WebContent
[after] 1:14  up 86 days,  7:24, 2 users, load averages: 1.98 1.95 2.25
    PID  %CPU     ELAPSED COMM
      647  17.7 86-07:00:57 /System/Library/PrivateFrameworks/SkyLight.framework/Resources/WindowServer
    92377   9.5 64-16:44:20 /System/Applications/Utilities/Screen Sharing.app/Contents/MacOS/Screen Sharing
      669   6.4 86-07:00:56 /usr/sbin/coreaudiod
    57835   1.5    08:14:09 /Users/abduallahmohamed/Applications/iTerm.app/Contents/MacOS/iTerm2
    55788   1.5    10:08:50 /Applications/Claude.app/Contents/MacOS/Claude
    70208   1.3 09-16:56:29 /System/Library/Frameworks/WebKit.framework/Versions/A/XPCServices/com.apple.WebKit.GPU.xpc/Contents/MacOS/com.apple.WebKit.GPU
    41750   1.3 01-14:11:12 /Users/abduallahmohamed/Library/Application Support/discord/app-0.0.425/Discord.app/Contents/Frameworks/Discord Helper (Renderer).app/Contents/MacOS/Discord Helper (Renderer)
    50837   1.2    16:29:48 /System/Library/Frameworks/WebKit.framework/Versions/A/XPCServices/com.apple.WebKit.WebContent.xpc/Contents/MacOS/com.apple.WebKit.WebContent
```

### Clock calibration

Every process now times a dependent 64-bit multiply chain, with an empty `asm volatile` barrier so the compiler cannot reassociate it. MUL latency is 3 cycles on Apple M-series. This run measured **0.743 ns per multiply → 4.04 GHz effective**, the M3 P-core maximum. The value was the same at the start and end of each process.

### Finding: v1.1 ran at a reduced clock

Rerunning the unchanged v1.1 kernels gives timings about **1.7–1.9× lower** than v1.1, uniformly across very different kernels. For example: float matrix apply 0.28 vs 0.49 ns; double quaternion chain 4.00 vs 7.44 ns.

**What is ruled out:**
- It is not E-cores. Forcing them with `taskpolicy -b` makes things **4–6× slower**, not 1.75×.
- It is not a code change: the kernels are identical.

**Most likely explanation:** the P-cores ran at roughly 2.2–2.3 GHz during the v1.1 run. That figure is inferred from the ratio; the cause (power or battery state) was not recorded and can't be established after the fact.

**Consequence:**
- v1.1's absolute nanoseconds are not comparable to v1.2's.
- v1.1's same-process paired ratios mostly are, but a few changed at full clock; see "What changed" below.
- From now on, the calibration row makes every run self-describing.

## 1. Lean–C differential testing

### Corpus (`gen_corpus.py`, seed 20261204): 20,760 cases, all evaluated by Lean

| category | cases |
|---|---|
| v1.1 boundary cases | 68 Q + 40 P |
| **exact limit**: N = INT64_MAX exactly; N(p)·N(q) = INT64_MAX exactly (and +1) | 2 Q + 12 P |
| random Q, \|components\| ≤ 10 / 10³ / 10⁶ / 2³¹ | 1000 each |
| random Q near 2^31.5, N within ±3e-9 relative of INT64_MAX | 1000 |
| **all** quaternions of prime norm p ≤ 100 (8(p+1) each for odd p, 24 for p = 2) | 8,680 Q |
| random products, bands 10 / 10³ / 10⁶ / 2³¹−1 | 500 each |
| products with N(p)·N(q) within ±1e-6 relative of INT64_MAX | 500 |
| prime words of length 2–4 (p ≤ 100): every multiplication step, plus the word's product | 2,958 P + 1,500 Q |
| **total** | **20,760 (15,250 Q, 5,510 P); 1,872 beyond int64** |

**Lean ran the whole corpus**, so no reduced Lean corpus was needed. `CrossCheck.lean` reads the corpus file inside `#eval` rather than elaborating a 20k-element literal, and `lake env lean CrossCheck.lean` takes about 41 s. There are three independent implementations:

| comparison | result |
|---|---|
| Lean `#eval` vs Python big integers (`gen_corpus.py --expect`) | **byte-identical**, 20,760 lines |
| Lean `qmul` vs Mathlib `ℍ[ℤ]` multiplication (inside Lean) | equal on all 5,510 products |
| C `__int128` path vs Lean, text byte for byte | **20,760 / 20,760** |
| C int64 **checked** path vs Lean (cases that fit in int64) | **18,888 / 18,888** |
| C int64 checked path reports overflow (cases beyond int64) | **1,872 / 1,872**; no wrong numbers, no false reports |
| the same, x86-64 build run under Rosetta 2 | identical results |

### Coverage of `primerot.h` (`coverage.sh`)

Measured with clang 19 source-based coverage: `-fprofile-instr-generate -fcoverage-mapping`, then `llvm-profdata` and `llvm-cov`. The inputs are the unit tests built three ways (default, `-DPR_NO_BUILTINS`, `-DPR_NO_INT128`) plus the cross-check.

| metric | v1.2 | before the v1.2 additions |
|---|---|---|
| lines | **100.00%** (250/250) | 93.20% (233/250) |
| functions | **100.00%** (46/46) | 93.48% |
| branches | **99.59%** (241/242) | 94.54% |
| regions | 88.82% (588/662) | 87.52% |

How coverage was raised:
- **New tests:**
  - invalid octahedral structs, and the array-apply default branch
  - `pr_quat_apply_checked`, `pr_quat_to_double`, `pr_imat_apply_to_double`
  - `pr_quat_reduce` on zero and negative input
  - approximation argument checks (NaN, K < 1)
  - overflow at every term and partial sum of `pr_imat_apply_checked`
  - 400,000 extreme-value products against an exact criterion
  - an exhaustive cancellation sweep of 50,625 products
  - exact-limit products
- **New build switches:** `PR_NO_BUILTINS` and `PR_NO_INT128` compile and test the portable fallback code. That code had never been compiled under clang before; all variants pass under UBSan.

The one uncovered branch is the "rounded quaternion is zero" guard in `pr_quat_from_axis_angle`. It is unreachable for K ≥ 1, because a unit 4-vector has a component of magnitude at least 1/2. The missed regions are mostly short-circuit sub-expressions in individual macro expansions; I didn't chase them.

### Mutation testing (`mutation_test.py`): 20/20 killed

Each mutant is one textual change to a copy of `primerot.h`. It is compiled against the unit tests and the Lean cross-check, first at plain -O2, then with UBSan if it survived.

**The first run killed 18/20.** The two survivors exposed real test gaps:
- **#6, `>` changed to `>=` in the checked multiply:** no test hit N(p)·N(q) exactly equal to INT64_MAX. Added: exact-limit products, using INT64_MAX = 7²·73·127·337·92737·649657 and 4-square representations of INT64_MAX/k, in both the unit tests and the corpus.
- **#12, INT64_MIN guard removed:** observable. With p = (INT64_MAX, INT64_MIN, 0, 0) and q = (1, 1, 0, 0), wrapped intermediate sums cancel into a small, wrong, valid-looking product (−1, −1, 0, 0). Added: an exhaustive cancellation sweep over p ∈ {0, ±1, MAX, MIN}⁴ and q ∈ {0, ±1}⁴.

**After those additions: 20/20 killed.** The configuration mutant #20 (int128 paths silently disabled) is the bug I introduced and caught while adding the build switches. It is now also guarded by a test asserting `PR_HAVE_INT128 == 1` whenever the compiler has `__int128`.

| # | mutant | result | killed by |
|---|---|---|---|
| 1 | qmul: sign flip in the i-component cross terms | KILLED | unit tests (236426 failing checks) (plain -O2) |
| 2 | matrix: swap entries m01 and m10 (int64) | KILLED | unit tests (411473 failing checks) (plain -O2) |
| 3 | matrix: sign flip in m12 (int64) | KILLED | unit tests (267833 failing checks) (plain -O2) |
| 4 | matrix: sign flip in m20 (int128 matrix only) | KILLED | Lean cross-check (plain -O2) |
| 5 | norm: c*c replaced by c*d | KILLED | unit tests (19083 failing checks) (plain -O2) |
| 6 | checked mul (fast u128 path): off-by-one, > MAX becomes >= MAX | KILLED | unit tests (12 failing checks) (plain -O2) |
| 7 | checked mul (fast u128 path): product-norm check dropped | KILLED | unit tests (8 failing checks) (plain -O2) |
| 8 | checked mul: small-component window widened 2^31 -> 2^32 (squares overflow) | KILLED | unit tests (1 failing checks) (plain -O2) |
| 9 | checked mul (int128 path): reject threshold 2^32 -> 2^30 (false rejections) | KILLED | unit tests (2 failing checks) (plain -O2) |
| 10 | checked mul (portable path): product-norm check dropped | KILLED | unit tests (7 failing checks) (plain -O2) |
| 11 | overflow helper: add overflow ignored (dropped carry) | KILLED | unit tests (17 failing checks) (plain -O2) |
| 12 | overflow helper: INT64_MIN guard in subtraction removed | KILLED | unit tests (1 failing checks) (plain -O2) |
| 13 | checked apply: only 2 of 3 terms checked | KILLED | unit tests (19994 failing checks) (plain -O2) |
| 14 | cube compose: sign taken from the wrong axis | KILLED | unit tests (877 failing checks) (plain -O2) |
| 15 | cube inverse: sign stored at the wrong index | KILLED | unit tests (48 failing checks) (plain -O2) |
| 16 | cube index table: one entry corrupted (row 1, column 2) | KILLED | unit tests (1 failing checks) (plain -O2) |
| 17 | cube array apply: parity dropped from the third sign | KILLED | unit tests (444 failing checks) (plain -O2) |
| 18 | approximation: full angle instead of half angle in cos | KILLED | unit tests (18 failing checks) (plain -O2) |
| 19 | reduce: factor 2 never divided out (g <= 1 -> g <= 2) | KILLED | unit tests (1 failing checks) (plain -O2) |
| 20 | config: library int128 paths silently disabled | KILLED | build error (cross_check.c) (plain -O2) |

## 2. Comparison with other exact or reproducible representations (`alt_reps.h`)

The two representations:
- **(a) Rational 3×3 matrix with a common denominator:** 9 int64 numerators plus 1 int64 denominator. Exact.
  - Composition: integer matrix product, with the denominators multiplied.
  - Optional gcd reduction: divide the 9 numerators and the denominator by their gcd.
  - Apply: the same arithmetic as the integer-quaternion matrix apply.
  - Overflow: the matrix product is bounded by den_A·den_B (Cauchy–Schwarz), so it overflows at the same point as the quaternion product N(p)·N(q), unless reduction shrinks the denominator.
- **(b) Q1.30 fixed-point quaternion (4 × int32):** reproducible, meaning pure integer arithmetic and bit-identical everywhere, but **not exact**.
  - Each product is rounded once per component, rounding half up, using only shifts of non-negative values, so nothing is implementation-defined.
  - Apply: convert to a Q1.30 matrix once, then compute round(M·v / 2³⁰) on int32 vectors.

Both have tests (442,850 checks):
- ratmat(p)·ratmat(q) = ratmat(pq) exactly
- the checked ratmat product overflows exactly when the checked quaternion product does
- reduction preserves the value and leaves gcd 1
- the rounding helper has exact floor semantics
- the fixed-point product is within half a Q1.30 unit
- the matrix entries and apply round correctly

### Timings (ns per op, -O2, 10 processes: median of process medians, 95% bootstrap CI, min). New rows in bold.

**Apply (per vector):**

| method | L1 (2K): median [95% CI] (min) | 1M: median [95% CI] (min) |
|---|---|---|
| a) float 3×3 matrix · vec | 0.279 [0.267, 0.286] (0.260) | 0.285 [0.283, 0.296] (0.280) |
| a) double 3×3 matrix · vec | 0.513 [0.513, 0.515] (0.512) | 0.581 [0.572, 0.588] (0.559) |
| b) double q v q* (literal) | 1.073 [1.070, 1.075] (1.063) | 1.099 [1.098, 1.106] (1.091) |
| b) double quaternion, optimized | 0.920 [0.919, 0.921] (0.915) | 0.950 [0.948, 0.952] (0.943) |
| c) double quaternion → matrix, then apply | 0.526 [0.519, 0.552] (0.514) | 0.576 [0.564, 0.584] (0.550) |
| d) octahedral, float, generic per-vector | 0.404 [0.404, 0.404] (0.403) | 0.490 [0.478, 0.513] (0.453) |
| d) octahedral, double, generic per-vector | 0.466 [0.465, 0.467] (0.457) | 0.812 [0.764, 0.828] (0.700) |
| e) octahedral, int32, generic per-vector | 0.406 [0.406, 0.407] (0.404) | 0.475 [0.473, 0.514] (0.455) |
| d) octahedral, float, array apply | 0.270 [0.267, 0.283] (0.260) | 0.283 [0.282, 0.287] (0.278) |
| d) octahedral, double, array apply | 0.381 [0.359, 0.397] (0.347) | 0.556 [0.553, 0.567] (0.529) |
| e) octahedral, int32, array apply | 0.257 [0.243, 0.274] (0.225) | 0.239 [0.237, 0.245] (0.233) |
| f) int-quaternion matrix, int64 (exact) | 1.501 [1.499, 1.502] (1.484) | 1.564 [1.563, 1.565] (1.546) |
| f) same, then ÷N → double | 1.613 [1.612, 1.614] (1.492) | 1.682 [1.679, 1.684] (1.569) |
| f) same, overflow-checked | 2.747 [2.646, 2.757] (2.562) | 2.583 [2.540, 2.585] (2.405) |
| **g) rational matrix (9 num + den), int64 (exact)** | 1.500 [1.499, 1.502] (1.484) | 1.563 [1.561, 1.565] (1.546) |
| **h) Q1.30 fixed-point matrix, int32 (reproducible, rounded)** | 2.098 [2.096, 2.099] (2.079) | 2.123 [2.121, 2.124] (1.985) |

**Composition throughput (per composition):**

| method | L1 (256/array): median [95% CI] (min) | large (2^20/array): median [95% CI] (min) |
|---|---|---|
| double 3×3 matrix | 2.219 [2.216, 2.221] (2.201) | 3.352 [3.343, 3.360] (3.304) |
| double quaternion | 1.395 [1.391, 1.396] (1.380) | 1.403 [1.401, 1.406] (1.382) |
| octahedral, perm/sign struct | 1.240 [1.232, 1.246] (1.210) | 1.296 [1.293, 1.302] (1.275) |
| octahedral, packed index | 0.293 [0.293, 0.293] (0.292) | 0.293 [0.293, 0.294] (0.272) |
| int64 qmul (exact) | 2.742 [2.741, 2.746] (2.737) | 2.748 [2.746, 2.758] (2.735) |
| int64 qmul, checked | 5.261 [5.228, 5.272] (5.078) | 5.347 [5.344, 5.364] (5.242) |
| **rational matrix (exact)** | 4.529 [4.525, 4.554] (4.506) | 4.853 [4.787, 4.964] (4.632) |
| **rational matrix, checked** | 8.926 [8.921, 8.929] (8.653) | 9.277 [9.266, 9.321] (9.242) |
| **rational matrix + gcd reduce** | 72.986 [72.233, 74.822] (70.587) | 96.073 [95.990, 96.112] (95.712) |
| **Q1.30 fixed-point qmul (rounded)** | 3.668 [3.664, 3.671] (3.650) | 3.687 [3.675, 3.704] (3.650) |

**Composition latency (x = x∘R[i]):**

| method | dependent chain, ns/step: median [95% CI] (min) |
|---|---|
| clock calibration: dependent int64 multiply | 0.743 [0.740, 0.743] (0.739) |
| double 3×3 matrix | 3.298 [3.296, 3.302] (3.126) |
| double quaternion | 3.997 [3.994, 3.999] (3.968) |
| octahedral, perm/sign struct | 5.081 [5.078, 5.083] (5.071) |
| octahedral, packed index | 1.988 [1.988, 1.989] (1.972) |
| int64 qmul (exact) | 3.224 [3.223, 3.230] (3.211) |
| int64 qmul, checked | 8.398 [8.301, 8.525] (8.150) |
| **rational matrix (exact)** | 4.979 [4.954, 5.171] (4.933) |
| **rational matrix, checked** | 10.133 [10.066, 10.256] (9.940) |
| **rational matrix + gcd reduce** | 29.186 [28.879, 29.499] (28.078) |
| **Q1.30 fixed-point qmul (rounded)** | 5.028 [5.025, 5.029] (5.012) |

Each latency chain is controlled the same way:
- **rational matrix:** factors are the matrices of norm ≤ 5 quaternions; every 24 steps the chain is reset to a dependent identity s·I / s, with s = sign of m₀₀.
- **int64 qmul:** same factors and same reset as v1.1.
- **Q1.30:** random unit-quaternion factors, no reset needed.

### Paired ratios (same-process baseline ÷ candidate, 95% bootstrap CI)

These cover every comparison, including the v1.1 comparisons at full clock.

| comparison (baseline ÷ candidate; > 1 = candidate faster) | setting | median ratio [95% CI] | supported (CI excludes 1)? |
|---|---|---|---|
| octahedral array apply int32 vs float matrix | L1_2K | 1.084 [1.024, 1.117] | **yes** |
| octahedral array apply int32 vs double matrix | L1_2K | 1.998 [1.896, 2.117] | **yes** |
| octahedral array apply float vs float matrix | L1_2K | 1.011 [0.965, 1.068] | no |
| octahedral array apply float vs double matrix | L1_2K | 1.903 [1.815, 1.925] | **yes** |
| octahedral array apply double vs float matrix | L1_2K | 0.738 [0.710, 0.751] | **yes** |
| octahedral array apply double vs double matrix | L1_2K | 1.359 [1.293, 1.431] | **yes** |
| octahedral array apply int32 vs float matrix | 1M | 1.192 [1.162, 1.206] | **yes** |
| octahedral array apply int32 vs double matrix | 1M | 2.431 [2.380, 2.456] | **yes** |
| octahedral array apply float vs float matrix | 1M | 1.010 [0.998, 1.022] | no |
| octahedral array apply float vs double matrix | 1M | 2.051 [2.021, 2.061] | **yes** |
| octahedral array apply double vs float matrix | 1M | 0.511 [0.502, 0.536] | **yes** |
| octahedral array apply double vs double matrix | 1M | 1.032 [1.030, 1.047] | **yes** |
| octahedral generic apply float vs float matrix | L1_2K | 0.691 [0.660, 0.706] | **yes** |
| octahedral generic apply float vs float matrix | 1M | 0.593 [0.560, 0.615] | **yes** |
| octahedral index compose vs double quaternion | L1_256 | 4.757 [4.747, 4.771] | **yes** |
| octahedral index compose vs double matrix | L1_256 | 7.576 [7.558, 7.583] | **yes** |
| octahedral index compose vs double quaternion | large_1M | 4.787 [4.777, 4.795] | **yes** |
| octahedral index compose vs double matrix | large_1M | 11.446 [11.384, 11.508] | **yes** |
| int64 qmul chain vs double quaternion chain | chain_4080 | 1.239 [1.237, 1.240] | **yes** |
| octahedral index chain vs double matrix chain | chain_4080 | 1.659 [1.657, 1.661] | **yes** |
| int64 apply vs double matrix apply | L1_2K | 0.342 [0.342, 0.343] | **yes** |
| int64 apply vs double matrix apply | 1M | 0.372 [0.365, 0.376] | **yes** |
| rational-matrix apply vs int-quaternion apply | L1_2K | 1.000 [0.999, 1.001] | no |
| Q1.30 fixed apply vs int-quaternion apply | L1_2K | 0.715 [0.714, 0.716] | **yes** |
| Q1.30 fixed apply vs float matrix | L1_2K | 0.132 [0.127, 0.136] | **yes** |
| Q1.30 fixed apply vs double matrix | L1_2K | 0.245 [0.245, 0.245] | **yes** |
| rational-matrix apply vs int-quaternion apply | 1M | 1.001 [0.999, 1.002] | no |
| Q1.30 fixed apply vs int-quaternion apply | 1M | 0.737 [0.736, 0.738] | **yes** |
| Q1.30 fixed apply vs float matrix | 1M | 0.134 [0.133, 0.139] | **yes** |
| Q1.30 fixed apply vs double matrix | 1M | 0.274 [0.270, 0.277] | **yes** |
| rational-matrix compose vs int64 qmul | L1_256 | 0.606 [0.602, 0.606] | **yes** |
| rational-matrix compose (checked) vs int64 qmul (checked) | L1_256 | 0.589 [0.585, 0.591] | **yes** |
| rational-matrix compose + gcd reduce vs int64 qmul | L1_256 | 0.038 [0.037, 0.038] | **yes** |
| rational-matrix compose vs double matrix | L1_256 | 0.490 [0.487, 0.490] | **yes** |
| Q1.30 fixed qmul vs int64 qmul | L1_256 | 0.748 [0.747, 0.749] | **yes** |
| Q1.30 fixed qmul vs double quaternion | L1_256 | 0.380 [0.379, 0.381] | **yes** |
| rational-matrix compose vs int64 qmul | large_1M | 0.566 [0.554, 0.580] | **yes** |
| rational-matrix compose (checked) vs int64 qmul (checked) | large_1M | 0.576 [0.575, 0.577] | **yes** |
| rational-matrix compose + gcd reduce vs int64 qmul | large_1M | 0.029 [0.029, 0.029] | **yes** |
| rational-matrix compose vs double matrix | large_1M | 0.689 [0.678, 0.701] | **yes** |
| Q1.30 fixed qmul vs int64 qmul | large_1M | 0.747 [0.742, 0.749] | **yes** |
| Q1.30 fixed qmul vs double quaternion | large_1M | 0.381 [0.379, 0.381] | **yes** |
| rational-matrix chain vs int64 qmul chain | chain_4080 | 0.648 [0.624, 0.652] | **yes** |
| rational-matrix chain (checked) vs int64 qmul chain (checked) | chain_4080 | 0.829 [0.810, 0.837] | **yes** |
| Q1.30 fixed chain vs int64 qmul chain | chain_4080 | 0.642 [0.641, 0.642] | **yes** |
| Q1.30 fixed chain vs double quaternion chain | chain_4080 | 0.795 [0.794, 0.796] | **yes** |

### Storage vs. error

Same 10,000 random rotations and K* as before; the earlier columns are byte-identical. For (a), the rational matrix is M(q)/N(q) of the rounded integer quaternion at the same K, gcd-reduced, sized for the largest reduced denominator over the samples: 9 signed numerators of (b+1) bits plus a b-bit denominator. A different rational approximation with a smaller denominator might exist; I didn't search for one.

| ε | int-quat K | (a) int-quat bits signed / canonical | smallest-three bits | **rational matrix: max reduced den → bits** | float32 quat | **Q1.30 quat** | octahedral index |
|---|---|---|---|---|---|---|---|
| 1e-02 | 256 | 40 / 39 | 29 | 65,923 → **179** | 128 (err 1.3e-07) | **128 (err 2.5e-09)** | 5 (24 rotations only) |
| 1e-03 | 2550 | 52 / 51 | 41 | 6,506,403 → **239** | 128 (err 1.3e-07) | **128 (err 2.5e-09)** | 5 (24 rotations only) |
| 1e-04 | 25214 | 64 / 63 | 50 | 635,788,553 → **309** | 128 (err 1.3e-07) | **128 (err 2.5e-09)** | 5 (24 rotations only) |
| 1e-05 | 257601 | 76 / 75 | 59 | 66,358,702,641 → **369** | 128 (err 1.3e-07) | **128 (err 2.5e-09)** | 5 (24 rotations only) |
| 1e-06 | 2643022 | 92 / 91 | 71 | 6,985,569,495,867 → **439** | 128 (err 1.3e-07) | **128 (err 2.5e-09)** | 5 (24 rotations only) |

### Drift of Q1.30 composition (`altreps drift`)

- **Setup:** 10 chains (seeds) of 10⁶ random unit-quaternion factors. Each factor is quantized once to Q1.30, then x ← x·f in Q1.30.
- **Reference:** the same, exactly representable factors multiplied in double.
- **Validation of the reference:** `drift_exact_check.py` recomputes chain 0 at n = 1000 with big integers (30,030-bit numerators). The double reference is within **1.6e-15** of exact, while Q1.30 is off by **1.25e-8**. So the reference is adequate: its error grows far more slowly than the fixed-point drift.

| n | max component err | norm drift | rotation err (normalized), Frobenius | rotation err (unit formula), Frobenius |
|---|---|---|---|---|
| 1000 | 1.35e-08 / 1.74e-08 | 3.13e-09 / 1.34e-08 | 3.67e-08 / 5.81e-08 | 5.87e-08 / 1.22e-07 |
| 10000 | 3.91e-08 / 7.19e-08 | 1.22e-08 / 5.59e-08 | 1.02e-07 / 2.38e-07 | 1.43e-07 / 2.66e-07 |
| 100000 | 1.54e-07 / 2.52e-07 | 7.90e-08 / 2.80e-07 | 4.54e-07 / 6.65e-07 | 5.83e-07 / 1.18e-06 |
| 1000000 | 3.98e-07 / 5.57e-07 | 1.84e-07 / 2.96e-07 | 1.32e-06 / 1.89e-06 | 1.44e-06 / 3.82e-06 |

```
n=1000: exact product has 30030 -bit numerators
  double reference max component error vs exact: 1.588e-15
  Q1.30 fixed-point max component error vs exact: 1.254e-08
```

The integer quaternion and the rational matrix have **zero drift**; they are exact, but overflow (next table). Q1.30 never overflows but drifts: about 1.3e-6 rotation error after 10⁶ compositions, growing roughly like √n.

### Overflow and exactness (`altreps overflow`)

The table gives the number of factors a product can have before the checked int64 product overflows, over 2,000 random chains per family (median [min, max], mean). The chain length is capped at 200.

| factor family | quaternion, checked | quaternion, checked + content gcd | ratmat, checked | ratmat, checked + gcd reduce | 
|---|---|---|---|---|
| odd prime norm p<=97 | 10 [9, 13], 10.42 | 10 [9, 14], 10.49 | 10 [9, 13], 10.42 | 10 [9, 14], 10.49 |
| prime norm p<=97 incl. 2 | 10 [9, 13], 10.43 | 10 [9, 14], 10.50 | 10 [9, 13], 10.43 | 10 [9, 14], 10.51 |
| K=1000 approximations | 3 [3, 3], 3.00 | 3 [3, 3], 3.00 | 3 [3, 3], 3.00 | 3 [3, 3], 3.00 |
| norm-2 factors only (the 24 of norm 2) | 62 [62, 62], 62.00 | 200 [200, 200], 200.00 | 62 [62, 62], 62.00 | 200 [200, 200], 200.00 |

What this shows:
- **Without reduction, quaternion and rational matrix overflow at exactly the same length.** This is expected: den(AB) = den(A)·den(B) = N(p)·N(q).
- **With reduction**, the matrix gcd and the quaternion content gcd perform the same in every family tested. For odd-prime and K = 1000 factors there is essentially no gain (mean 10.42 → 10.49). For the norm-2 factors, both reductions keep the product small indefinitely (200 = the cap), against 62 factors without.
- **No family was found where the rational matrix outlasts the quaternion with content reduction.** The rational matrix costs 2.5× the storage (10 vs 4 int64 words) and is slower to compose.

### Summary

| | int quaternion (ours) | rational matrix (a) | Q1.30 fixed quaternion (b) |
|---|---|---|---|
| exact? | yes | yes | no; ~1.3e-6 rotation error after 10⁶ compositions |
| reproducible? | yes | yes | yes |
| overflows int64? | at N(p)·N(q) > 2⁶³ | at the same point (reduction ≈ quaternion content reduction) | never (stays near the unit sphere) |
| storage at ε = 1e-4 | 63–64 bits | 309 bits | 128 bits (error 2.5e-9) |
| compose throughput (L1) | 2.74 ns | 4.53 ns (0.61×); with gcd 73 ns | 3.67 ns (0.75×) |
| compose latency | 3.22 ns | 4.98 ns (0.65×) | 5.03 ns (0.64×) |
| apply (L1, per vector) | 1.50 ns | 1.50 ns (identical arithmetic; ratio 1.000) | 2.10 ns (0.72×); rounding, int32 in / int32 out |

Every difference in this table, except rational-matrix apply vs int-quaternion apply, is statistically supported by its paired CI.

## 3. Second platform: `.github/workflows/bench.yml`

**What the workflow does:**
- **Trigger:** `workflow_dispatch` only, with an optional `procs` input (default 5). No push or PR trigger.
- **Matrix:** `ubuntu-24.04` (x86-64) and `ubuntu-24.04-arm` (ARM64), `fail-fast: false`, `timeout-minutes: 20` per job.
- **Compiler:** the system `clang` if present, otherwise `gcc`.
- **Steps, in order:**
  - unit tests with UBSan, in all three build variants
  - alt-rep tests
  - the Lean cross-check against the committed Lean output
  - the Python oracle compared byte for byte with the committed Lean output
  - `run_bench.py --procs N --no-werror --out ci_out/<os>`
  - storage, drift and overflow experiments
  - a `RESULTS_snippet.md` written to the job summary
  - upload of `ci_out/` as an artifact
- **Status of its numbers:** CI VMs are shared and noisy, so the workflow's numbers are **preliminary cross-platform evidence**, not a substitute for the controlled runs above.

**Portability:**
- Timing uses `clock_gettime(CLOCK_MONOTONIC)`, with `_POSIX_C_SOURCE` set.
- `__builtin_*_overflow` is guarded (`PR_NO_BUILTINS` forces the portable path).
- `__int128` is guarded (`PR_HAVE_INT128`; `cross_check.c` requires it and both runners have it).
- The calibration barrier `asm volatile` is guarded by `__GNUC__`/`__clang__`.
- `run_bench.py` uses Linux `ps --sort` and `/proc/cpuinfo`.
- Nothing is Apple-specific.

**Local verification** (the workflow has not run on GitHub yet; the coordinator will trigger it):
- The YAML parses with PyYAML: trigger `workflow_dispatch`, matrix of 2, 10 steps.
- Every `run:` step was executed locally in order, with expressions substituted, CC = clang 19 and 1 benchmark process, all passing. Outputs landed in `build/ci_smoke/`.
- A full **x86-64 build run under Rosetta 2** passed: 784,089 unit checks, 442,850 alt-rep checks, and 20,760/20,760 cross-check cases.
- **Not tested locally:** GCC (the Homebrew gcc-15 install does not match the macOS SDK) and glibc headers. The CI runs are the first test of those.
- **Expected time:** about 7 s per benchmark process on the M3. Even at 3–4× slower on a VM, `--procs 5` plus tests stays well under 20 minutes per job.

## What changed in the conclusions vs v1.1

| claim | v1.1 (reduced clock) | v1.2 (4.04 GHz, same machine) |
|---|---|---|
| octahedral int32 array apply vs float matrix, 1M | 1.06× [0.95, 1.17], **not supported** | **1.19× [1.16, 1.21], supported** |
| octahedral int32 array apply vs float matrix, L1 | 1.16× [1.11, 1.22] | 1.08× [1.02, 1.12] (smaller, still supported) |
| octahedral float array apply vs float matrix | tie | tie (1.01×, not supported, both sizes) |
| octahedral double array vs double matrix, 1M | 1.08×, supported | 1.03× [1.030, 1.047], supported but tiny |
| octahedral index compose vs double matrix, large | 7.8× | **11.4×** (the 216 MB matrix kernel becomes memory-bound at full clock: 3.35 vs 2.22 ns in L1) |
| octahedral index compose vs double quaternion | 4.7–4.9× | 4.76–4.79× (unchanged) |
| int64 qmul chain vs double quaternion chain | 1.24× | 1.24× (unchanged) |
| cost of ÷N for a double output | +0.4% ("negligible") | **+7.5%** (1.613 vs 1.501 ns L1; 1.682 vs 1.564 ns 1M); now measurable |
| int64 apply vs double matrix | 0.30–0.32× | 0.34–0.37× |
| absolute ns | — | about 1.7–1.9× lower everywhere; see "Clock" |


---

## Archived: primerot v1.1 — exact 3D rotations in C: tests, C-to-Lean cross-check, benchmarks, storage

> **Archived v1.1 report, kept verbatim.**
> - Its CSVs (`bench_results.csv`, `bench_summary.csv`, `paired_ratios.csv`, `bench_env.txt`) are now in `v1.1/`.
> - Its absolute timings were measured at a reduced CPU clock, about 1.7–1.9× slower than the 4.04 GHz v1.2 run; see "Clock" above.
> - Its paired ratios are mostly comparable; the exceptions are listed under "What changed in the conclusions vs v1.1".
> - Its 108-case cross-check is superseded by the 20,760-case corpus, which includes those 108 cases.

All numbers in this file come from one clean run set on 2026-12-04, produced by:
- `python3 run_bench.py --procs 10`, which runs the tests, then the cross-check, then 10 benchmark processes at -O2
- `build/storage`, which produces the storage table (unchanged from v1.0 and re-verified byte-identical)

The raw data is in:
- `bench_results.csv`: per process and per benchmark
- `bench_summary.csv`: across processes, with CIs
- `paired_ratios.csv`
- `storage_results.csv`
- `bench_env.txt`: machine state before and after the run
- `lean_crosscheck.txt`: Lean output

The two layers are called "octahedral" (the 24 rotations of the cube, i.e. the rotation group of the octahedron) and "integer-quaternion". In the code the octahedral layer is `pr_cube_*`.

### Files

| file | purpose |
|---|---|
| `primerot.h` | header-only C99 library: octahedral layer, integer quaternions, approximation, checked and `__int128` variants (now including `pr_quat_norm_i128` and `pr_quat_matrix_i128`), overflow and reproducibility docs |
| `test_primerot.c` | correctness tests |
| `cross_check.c` | C-to-Lean cross-check against `lean_crosscheck.txt` |
| `../lean/PrimeRotations/CrossCheck.lean` | `#eval`s the Lean definitions to produce `lean_crosscheck.txt`. It is not imported by the library root `PrimeRotations.lean` |
| `bench_primerot.c` | timing kernels; prints one CSV row per benchmark; `argv[1]` rotates the kernel order |
| `run_bench.py` | builds; runs the tests and the cross-check (aborts on any failure); records machine state; runs N benchmark processes; writes the CSVs and tables |
| `storage_primerot.c` | bits per rotation vs. error |

### Setup and machine state

- **Machine:** Apple M3 (4 P-cores + 4 E-cores, 128 KB L1D per P-core, 16 MB L2), macOS 26 (Darwin 25.5).
- **Compiler and flags:** Homebrew clang 19.1.6, `-std=c99 -O2 -Wall -Wextra -Werror`.
- **This run is -O2 only.** v1.0 found -O2 and -O3 -mcpu=native indistinguishable for every kernel. `run_bench.py --configs O2,O3native` reproduces both.

**Checks before timing (`ps -Ao pcpu,comm -r` and `uptime`):**
- No Lean or lake processes, no benchmark or test processes of mine, no stray processes.
- About a minute before the run, one Safari WebContent process was at about 116% CPU. I waited until it dropped, sampling every 10 s, before starting.
- What remained during the run was desktop and screen-sharing overhead: WindowServer about 33–40%, avconferenced about 20–25%, Screen Sharing about 14–19%.
- The "after" snapshot shows another Safari WebContent process at 81% (ps `%CPU` is a decaying average), so some browser activity overlapped the end of the run.
- The benchmark is single-threaded, and the machine has 8 cores.

**Load average:** 2.57 (1 min) before the run and 2.69 after. Full snapshots:

```
[before] 0:36  up 86 days,  6:46, 2 users, load averages: 2.57 2.98 3.41
      PID  %CPU     ELAPSED COMM
      647  32.8 86-06:22:50 /System/Library/PrivateFrameworks/SkyLight.framework/Resources/WindowServer
    91135  20.5 64-16:08:40 /usr/libexec/avconferenced
    92377  14.0 64-16:06:13 /System/Applications/Utilities/Screen Sharing.app/Contents/MacOS/Screen Sharing
    40233   9.4 02-08:02:02 /System/Library/PrivateFrameworks/XprotectFramework.framework/Versions/A/XPCServices/XprotectService.xpc/Contents/MacOS/XprotectService
    37472   9.1 02-17:03:01 /System/Library/Frameworks/VideoToolbox.framework/Versions/A/XPCServices/VTDecoderXPCService.xpc/Contents/MacOS/VTDecoderXPCService
    90456   6.8       12:12 /System/Library/Frameworks/WebKit.framework/Versions/A/XPCServices/com.apple.WebKit.WebContent.xpc/Contents/MacOS/com.apple.WebKit.WebContent
      669   6.8 86-06:22:49 /usr/sbin/coreaudiod
    70200   1.9 09-16:18:23 /System/Volumes/Preboot/Cryptexes/App/System/Applications/Safari.app/Contents/MacOS/Safari
[after] 0:36  up 86 days,  6:47, 2 users, load averages: 2.69 2.97 3.39
      PID  %CPU     ELAPSED COMM
    50221  81.0    17:07:19 /System/Library/Frameworks/WebKit.framework/Versions/A/XPCServices/com.apple.WebKit.WebContent.xpc/Contents/MacOS/com.apple.WebKit.WebContent
      647  40.1 86-06:23:21 /System/Library/PrivateFrameworks/SkyLight.framework/Resources/WindowServer
    91135  24.8 64-16:09:11 /usr/libexec/avconferenced
    92377  18.8 64-16:06:44 /System/Applications/Utilities/Screen Sharing.app/Contents/MacOS/Screen Sharing
    90456   9.9       12:43 /System/Library/Frameworks/WebKit.framework/Versions/A/XPCServices/com.apple.WebKit.WebContent.xpc/Contents/MacOS/com.apple.WebKit.WebContent
    37472   9.6 02-17:03:32 /System/Library/Frameworks/VideoToolbox.framework/Versions/A/XPCServices/VTDecoderXPCService.xpc/Contents/MacOS/VTDecoderXPCService
      669   6.4 86-06:23:20 /usr/sbin/coreaudiod
    55788   3.0    09:31:14 /Applications/Claude.app/Contents/MacOS/Claude
```

### Correctness

**Unit tests (`test_primerot.c`): 784,034 checks, 0 failures.**
- Run by `run_bench.py` before timing.
- Also run with Homebrew clang 19 and Apple clang 15, at -O0, -O2 and -O3 -mcpu=native, each with `-fsanitize=undefined -fno-sanitize-recover=all`; also `-Wall -Wextra -Werror -pedantic`.
- AddressSanitizer's runtime does not initialize on this machine, so it was not used.

The coverage is as in v1.0:
- octahedral group closure, compose, inverse, index table, every apply path
- all Python reference points: (1,0,0) Z-then-X → (0,0,1); (3,4,0) Z → (−4,3,0); the 3-4-5 rotation of (5,0,0) → (3,4,0)
- the 2+k, 3+2k and 1+i/j/k matrices
- M(pq) = M(p)M(q), MᵀM = N²I and det = N³ on 20,000 random pairs
- every checked function on both sides of its limit
- `pr_quat_mul_checked` (two `__int128` fast paths) equals the portable path and an independent exact evaluation of N(p)·N(q) ≤ INT64_MAX, on 200,000 random, near-boundary and extreme inputs

#### C-to-Lean cross-check

**Result: 108 cases. All 108 match Lean exactly (int128 text), all 89 int64-fitting cases match via the checked int64 functions, and all 19 beyond-int64 cases report overflow. 0 failures.**

How it works:
- **Lean side.** `CrossCheck.lean` uses `#eval` on the Lean definitions `rotInt`, `qnorm`, `qmul` and the Mathlib product on `ℍ[ℤ]`, all exact integers. It runs over a fixed, deterministically generated list:
  - 68 single quaternions → N and the 9 matrix entries
  - 40 products → the 4 components and the product norm
  - one line of text per case

  It was run with `lake env lean CrossCheck.lean` against the current build. In all 40 product cases, the Mathlib `ℍ[ℤ]` product equals `qmul` (Lean prints `H ok`).
- **The cases.**
  - small and named: 0, units, 2+k, 3+2k, 1+i/j/k, the Python factorization word, the K = 1000 benchmark quaternion
  - random components up to 1e3, 1e6 and 1e9
  - N at the int64 limit: (3037000499,0,0,0) with N = 9.2233720309e18 ≤ INT64_MAX, and (3037000500,0,0,0) just above; a four-component quaternion with N maximal ≤ INT64_MAX and its +1 neighbour just above; (2³¹,2³¹,0,0) with N = 2⁶³ = INT64_MAX + 1; all four components near 2^30.5; components near 2^31.5
  - products whose norm sits just below and just above the checked-multiply limit: (2+k)·(s,0,0,0) with s = ⌊√(MAX/5)⌋ and s+1, and the same with 3+2k
  - the product of 27 factors 2+k (fits) and of 28 factors (does not)
  - (2e9,2e9,0,0)², whose components fit in int64 but whose norm does not
  - 2³¹·2³¹, where the component 2⁶² fits but the norm 2¹²⁴ does not
- **C side.** `cross_check.c` parses each line's inputs, recomputes every value with `primerot.h`, re-prints the line in the same format, and compares the text byte for byte:
  - **With the `__int128` functions:** 108/108 lines identical.
  - **With the int64 checked functions** (`pr_quat_norm_checked`, `pr_quat_matrix_checked`, `pr_quat_mul_checked` plus its portable path): in the 89 cases where every value fits in int64, they succeed and their text is identical (89/89). In the 19 cases where a value exceeds int64, they report overflow: 19/19, with no wrong numbers returned and no false overflow reports.
- **Sensitivity check.** Changing one digit in two Lean lines makes the program report 4 mismatches and fail.

#### Approximation error, and the Lean-proved bound

The bound is **machine-checked in Lean**:
- **Theorem:** `round_rotation_frobenius` in `lean/PrimeRotations/ApproxTight.lean` proves ‖R(round(K·u)) − R(u)‖_F ≤ **2√2/K** for every unit quaternion u and every K > 1.
- **What it replaces:** v1.0's 2√2·asin(1/K) bound, which was only derived on paper. The Lean result is sharper and implies it (`round_rotation_arcsin`).
- **The test now asserts it:** `test_primerot.c` checks err ≤ 2√2/K, with 1e-12 slack for double rounding inside the test.

Measured maximum Frobenius error. These are **maxima over the samples, not bounds**:

| K | 1e1 | 1e2 | 1e3 | 1e4 | 1e5 | 1e6 | 1e7 | 1e8 |
|---|---|---|---|---|---|---|---|---|
| max err (2000 samples) | 2.50e-1 | 2.48e-2 | 2.46e-3 | 2.49e-4 | 2.53e-5 | 2.40e-6 | 2.52e-7 | 2.69e-8 |
| max err · K | 2.50 | 2.48 | 2.46 | 2.49 | 2.53 | 2.40 | 2.52 | 2.69 |

The bound was also tested at small K, where it is tightest, with 20,000 samples each. Maximum err·K was 2.43 / 2.41 / 2.58 / 2.68 / 2.50 / 2.65 / 2.61 / 2.64 at K = 1.5 / 2 / 2.5 / 3 / 4 / 5 / 7 / 9, all below 2√2 ≈ 2.828.

**Scope of the Lean link.**
- The Lean theorem is about exact real inputs and Mathlib's `round`, which rounds ties up.
- `pr_quat_from_axis_angle` uses `llround`, which rounds ties away from zero, on K·u computed in double with libm.
- The proof only needs |qᵢ − K·uᵢ| ≤ 1/2, which both rounding rules satisfy. The C inputs carry floating-point error of order 1e-16, so the C result is covered up to that error.
- The cross-check links the *integer* definitions (`rotInt`, `qnorm`, `qmul`) exactly. The *approximation* is linked through the shared bound, not by bit-level comparison.

### Reproducibility

- **Integer layer:** qmul, norm, matrix, apply, and their checked and `__int128` variants are pure integer arithmetic. Within the documented bounds they are bit-reproducible on every platform, and they agree exactly with the Lean definitions on the 108 cross-check cases.
- **Approximation:** `pr_quat_from_axis_angle` uses libm `sin`, `cos` and `sqrt`, which are not correctly rounded. When K·component lands near a half-integer, the rounded integer quaternion can differ across platforms. Share the integer q, not the axis-angle.
- **Timings:** these are specific to this machine, compiler and system load.

### Benchmark method

**Per process.**
- For each benchmark row: 3 warm-up runs, then 15 timed runs, in ns per operation.
- The process reports the median, mean, sample standard deviation and min of those 15 runs (`bench_results.csv`).
- 10 separate processes are run. Process i passes offset i, which rotates the order of kernels within each group, so no kernel always runs first or last.

**Across processes** (`bench_summary.csv`), each table row gives:
- **median** of the 10 process medians
- **95% CI** for that median: *percentile bootstrap over the 10 process medians, 10,000 resamples* (seed 1). With n = 10, the bootstrap median takes only a few distinct values, so the CI endpoints land on or between order statistics, and the interval can be narrow when processes agree closely. The exact order-statistic interval for n = 10 is [x₍₂₎, x₍₉₎] at 97.9% coverage; it is wider and can be recomputed from `bench_results.csv`.
- **min** of the mins; **mean** of the means; **sd** of the 10 medians; **median within-process sd**

**Paired comparisons** (`paired_ratios.csv`).
- Each ratio is baseline time ÷ candidate time, with both times from the **same process**, so slow drift on the machine cancels.
- Reported: median of the 10 per-process ratios and its 95% percentile bootstrap CI (10,000 resamples).
- A difference counts as **statistically supported** when the CI excludes 1.0. The per-process ratios are in the CSV.

**Fairness.**
- All kernels, baselines included, take `restrict` pointers and are written so the compiler can vectorize them.
- Every kernel is `noinline`, and rotation parameters are read from `volatile`s, so nothing is constant-folded.
- Outputs go to memory and are folded into a checksum stored to a `volatile` sink after every run.
- Before timing, a sanity check confirms all methods compute the same rotation: double methods agree to 7e-10 absolute, octahedral kernels equal the integer matrix exactly, and int-quaternion→double equals the exact integer result ÷ N.

**Inputs.**
- **Vectors:** integer coordinates in [−1e6, 1e6], stored as float, double, int32 and int64.
- **Generic rotation:** axis (1,2,3), angle 0.7 rad. Its integer version is the K = 1000 approximation (939, 92, 183, 275), N = 999,299.
- **Octahedral rotation:** index 13.

**Settings.**
- **apply / 1M:** 2²⁰ vectors in AoS layout with separate in/out arrays (12–24 MB per array).
- **apply / L1_2K:** 2048 vectors × 512 calls (≤ 96 KB working set, against a 128 KB L1D).
- **compose / L1_256:** C[i] = A[i]∘B[i] with **256 elements per array for every method**, repeated 4096×. The largest working set (3 arrays of double 3×3) is 54 KB, so everything is L1-resident.
- **compose / large_1M:** 2²⁰ elements per array for every method, one pass. Working sets are 216 MB (double matrix), 96 MB (double and int64 quaternion), 18 MB (octahedral struct) and 3 MB (octahedral index).
- **latency / chain_4080:** x = x∘R[i] for i = 0…4079, each step depending on the previous one, repeated 257× (1,048,560 steps).
  - **int64 overflow control:** factors have components in −2…2 and norm 1…5. Every 24 steps, x is replaced by ((x.a >> 63) | 1, 0, 0, 0), a unit quaternion that still depends on x, so the chain is never broken and N ≤ 5²⁴ ≈ 6e16. The reset costs about 2 integer ops per 24 steps and is included in the time.

### Results (ns per operation, -O2, 10 processes)

#### Per-vector apply, 1M vectors

| method | median of 10 process medians | 95% CI (bootstrap) | min | mean | sd of medians | median in-process sd |
|---|---|---|---|---|---|---|
| a) float 3×3 matrix · vec | 0.497 | [0.493, 0.505] | 0.487 | 0.523 | 0.009 | 0.025 |
| a) double 3×3 matrix · vec | 0.968 | [0.953, 0.975] | 0.938 | 1.000 | 0.024 | 0.083 |
| b) double q v q* (literal, 2 Hamilton products) | 1.913 | [1.911, 1.916] | 1.897 | 1.962 | 0.019 | 0.081 |
| b) double quaternion, optimized (t = 2u×v; v + wt + u×t) | 1.659 | [1.656, 1.669] | 1.641 | 1.698 | 0.017 | 0.088 |
| c) double quaternion → matrix once, then apply | 0.958 | [0.955, 0.963] | 0.935 | 0.987 | 0.010 | 0.078 |
| d) octahedral, float, generic per-vector `pr_cube_apply_f` | 0.957 | [0.928, 0.971] | 0.799 | 0.928 | 0.037 | 0.099 |
| d) octahedral, double, generic per-vector | 1.282 | [1.260, 1.307] | 1.121 | 1.278 | 0.026 | 0.095 |
| e) octahedral, int32, generic per-vector | 0.914 | [0.901, 0.970] | 0.794 | 0.930 | 0.051 | 0.085 |
| d) octahedral, float, array apply (24 specialized loops) | 0.536 | [0.495, 0.563] | 0.482 | 0.541 | 0.035 | 0.025 |
| d) octahedral, double, array apply | 0.897 | [0.843, 0.954] | 0.791 | 0.924 | 0.060 | 0.065 |
| e) octahedral, int32, array apply | 0.477 | [0.428, 0.522] | 0.406 | 0.495 | 0.053 | 0.062 |
| f) int-quaternion matrix, int64 (exact numerators) | 3.193 | [2.898, 3.862] | 2.870 | 3.302 | 0.435 | 0.074 |
| f) same, then ÷N → double | 3.131 | [2.942, 3.388] | 2.890 | 3.198 | 0.354 | 0.108 |
| f) same, overflow-checked | 4.669 | [4.646, 4.697] | 4.463 | 4.742 | 0.106 | 0.102 |

#### Per-vector apply, 2K vectors, L1-resident

| method | median of 10 process medians | 95% CI (bootstrap) | min | mean | sd of medians | median in-process sd |
|---|---|---|---|---|---|---|
| a) float 3×3 matrix · vec | 0.483 | [0.472, 0.528] | 0.447 | 0.526 | 0.132 | 0.010 |
| a) double 3×3 matrix · vec | 0.898 | [0.895, 0.911] | 0.892 | 0.972 | 0.223 | 0.010 |
| b) double q v q* (literal, 2 Hamilton products) | 1.860 | [1.859, 1.862] | 1.852 | 1.940 | 0.177 | 0.009 |
| b) double quaternion, optimized (t = 2u×v; v + wt + u×t) | 1.601 | [1.601, 1.603] | 1.595 | 1.620 | 0.026 | 0.006 |
| c) double quaternion → matrix once, then apply | 0.911 | [0.907, 0.948] | 0.895 | 0.935 | 0.035 | 0.015 |
| d) octahedral, float, generic per-vector `pr_cube_apply_f` | 0.706 | [0.704, 0.707] | 0.703 | 0.709 | 0.002 | 0.004 |
| d) octahedral, double, generic per-vector | 0.812 | [0.806, 0.814] | 0.795 | 0.814 | 0.005 | 0.010 |
| e) octahedral, int32, generic per-vector | 0.708 | [0.707, 0.709] | 0.704 | 0.709 | 0.001 | 0.004 |
| d) octahedral, float, array apply (24 specialized loops) | 0.465 | [0.459, 0.480] | 0.446 | 0.471 | 0.016 | 0.006 |
| d) octahedral, double, array apply | 0.653 | [0.624, 0.684] | 0.588 | 0.659 | 0.047 | 0.015 |
| e) octahedral, int32, array apply | 0.422 | [0.398, 0.446] | 0.280 | 0.422 | 0.028 | 0.019 |
| f) int-quaternion matrix, int64 (exact numerators) | 2.783 | [2.781, 2.785] | 2.777 | 2.795 | 0.012 | 0.008 |
| f) same, then ÷N → double | 2.793 | [2.792, 2.795] | 2.784 | 2.805 | 0.002 | 0.012 |
| f) same, overflow-checked | 4.779 | [4.773, 4.782] | 4.699 | 4.911 | 0.333 | 0.021 |

#### Composition throughput, L1-resident (256 elements per array for every method)

| method | median of 10 process medians | 95% CI (bootstrap) | min | mean | sd of medians | median in-process sd |
|---|---|---|---|---|---|---|
| double 3×3 matrix | 3.746 | [3.745, 3.753] | 3.736 | 3.777 | 0.009 | 0.010 |
| double quaternion | 2.411 | [2.409, 2.413] | 2.402 | 2.417 | 0.004 | 0.006 |
| octahedral, perm/sign struct | 2.146 | [2.128, 2.151] | 2.097 | 2.145 | 0.017 | 0.007 |
| octahedral, packed index (24×24 table) | 0.493 | [0.492, 0.495] | 0.489 | 0.496 | 0.002 | 0.004 |
| int64 qmul | 5.110 | [5.105, 5.113] | 5.096 | 5.114 | 0.004 | 0.011 |
| int64 qmul, checked (incl. product norm) | 9.136 | [9.128, 9.139] | 8.922 | 9.123 | 0.064 | 0.027 |

#### Composition throughput, large (2²⁰ elements per array for every method)

| method | median of 10 process medians | 95% CI (bootstrap) | min | mean | sd of medians | median in-process sd |
|---|---|---|---|---|---|---|
| double 3×3 matrix | 4.000 | [3.976, 4.020] | 3.932 | 4.083 | 0.022 | 0.137 |
| double quaternion | 2.426 | [2.423, 2.435] | 2.408 | 2.457 | 0.006 | 0.066 |
| octahedral, perm/sign struct | 2.247 | [2.245, 2.252] | 2.220 | 2.259 | 0.006 | 0.034 |
| octahedral, packed index (24×24 table) | 0.511 | [0.510, 0.514] | 0.507 | 0.514 | 0.003 | 0.005 |
| int64 qmul | 5.147 | [5.136, 5.178] | 5.097 | 5.176 | 0.034 | 0.063 |
| int64 qmul, checked (incl. product norm) | 9.381 | [9.349, 9.404] | 9.230 | 9.387 | 0.036 | 0.097 |

#### Composition latency, dependent chain x = x∘R[i] (ns per step)

| method | median of 10 process medians | 95% CI (bootstrap) | min | mean | sd of medians | median in-process sd |
|---|---|---|---|---|---|---|
| double 3×3 matrix | 5.725 | [5.723, 5.732] | 5.713 | 5.758 | 0.105 | 0.011 |
| double quaternion | 7.438 | [7.429, 7.442] | 7.394 | 7.465 | 0.057 | 0.015 |
| octahedral, perm/sign struct | 9.459 | [9.446, 9.467] | 9.434 | 9.465 | 0.011 | 0.018 |
| octahedral, packed index (24×24 table) | 3.697 | [3.696, 3.701] | 3.688 | 3.703 | 0.005 | 0.009 |
| int64 qmul | 6.003 | [5.998, 6.005] | 5.978 | 6.005 | 0.006 | 0.012 |
| int64 qmul, checked (incl. product norm) | 15.220 | [15.216, 15.233] | 15.178 | 16.046 | 0.355 | 0.018 |

#### Paired ratios (same-process baseline ÷ candidate)

| comparison (baseline ÷ candidate; > 1 = candidate faster) | setting | median ratio | 95% CI | CI excludes 1? |
|---|---|---|---|---|
| octahedral array apply int32 vs float matrix | L1_2K | 1.160 | [1.112, 1.219] | **yes** |
| octahedral array apply int32 vs double matrix | L1_2K | 2.122 | [2.032, 2.259] | **yes** |
| octahedral array apply float vs float matrix | L1_2K | 1.040 | [0.985, 1.153] | no (not supported) |
| octahedral array apply float vs double matrix | L1_2K | 1.941 | [1.869, 2.003] | **yes** |
| octahedral array apply double vs float matrix | L1_2K | 0.732 | [0.702, 0.829] | **yes** |
| octahedral array apply double vs double matrix | L1_2K | 1.390 | [1.317, 1.460] | **yes** |
| octahedral array apply int32 vs float matrix | 1M | 1.057 | [0.952, 1.171] | no (not supported) |
| octahedral array apply int32 vs double matrix | 1M | 2.032 | [1.845, 2.238] | **yes** |
| octahedral array apply float vs float matrix | 1M | 0.928 | [0.879, 1.019] | no (not supported) |
| octahedral array apply float vs double matrix | 1M | 1.793 | [1.712, 1.969] | **yes** |
| octahedral array apply double vs float matrix | 1M | 0.553 | [0.520, 0.612] | **yes** |
| octahedral array apply double vs double matrix | 1M | 1.081 | [1.017, 1.173] | **yes** |
| octahedral generic apply float vs float matrix | L1_2K | 0.685 | [0.668, 0.736] | **yes** |
| octahedral generic apply float vs float matrix | 1M | 0.524 | [0.510, 0.545] | **yes** |
| octahedral index compose vs double quaternion | L1_256 | 4.887 | [4.880, 4.895] | **yes** |
| octahedral index compose vs double matrix | L1_256 | 7.597 | [7.583, 7.613] | **yes** |
| octahedral index compose vs double quaternion | large_1M | 4.745 | [4.731, 4.765] | **yes** |
| octahedral index compose vs double matrix | large_1M | 7.799 | [7.765, 7.871] | **yes** |
| int64 qmul chain vs double quaternion chain | chain_4080 | 1.239 | [1.238, 1.240] | **yes** |
| octahedral index chain vs double matrix chain | chain_4080 | 1.549 | [1.548, 1.550] | **yes** |
| int64 apply vs double matrix apply | L1_2K | 0.323 | [0.322, 0.327] | **yes** |
| int64 apply vs double matrix apply | 1M | 0.301 | [0.248, 0.335] | **yes** |

### Storage vs. error

This table is unchanged from v1.0. Re-running `build/storage` reproduces `storage_results.csv` byte for byte.

Error is the maximum Frobenius error of the rotation matrix over 10,000 random rotations, uniform on SO(3) with a fixed seed.

How each encoding is counted:
- **(a) Integer quaternion.** q = round(K·q̂), with K known to the decoder.
  - *Signed:* 4 × (ceil(log₂(K+1)) + 1) bits, the minimum two's-complement width for [−K, K].
  - *Canonical:* use q ~ −q to make a ≥ 0, then 4 magnitudes plus 3 sign bits: 4·ceil(log₂(K+1)) + 3.
  - *How K is chosen:* bisection, then an exhaustive downward scan. All K ≤ 5000 are checked; above that, the window [0.95K*, K*) is scanned, capped at 3000 values. The maximum error is not strictly monotone in K, so a smaller passing K outside the window cannot be ruled out.
- **(b) Smallest-three.** Flip so the largest-magnitude component is positive, drop it and store its position in 2 bits, quantize the other three uniformly to b bits on [−1/√2, 1/√2], and reconstruct the dropped one as √(1 − Σ). Total 3b + 2 bits.
- **(c) float32 quaternion:** 128 bits.
- **(d) Octahedral index:** 5 bits, exact for the 24 rotations only; not a general encoding.

| ε (max Frobenius error) | (a) int-quat K | its max err | (a) bits, signed | (a) bits, canonical q~−q | (b) smallest-three b | its max err | (b) bits = 3b+2 | (c) float32 quat | (d) octahedral index |
|---|---|---|---|---|---|---|---|---|---|
| 1e-02 | 256 | 1.00e-02 | 40 | 39 | 9 | 9.80e-03 | **29** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |
| 1e-03 | 2550 | 1.00e-03 | 52 | 51 | 13 | 5.54e-04 | **41** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |
| 1e-04 | 25214 | 9.91e-05 | 64 | 63 | 16 | 7.75e-05 | **50** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |
| 1e-05 | 257601 | 9.99e-06 | 76 | 75 | 19 | 9.74e-06 | **59** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |
| 1e-06 | 2643022 | 9.81e-07 | 92 | 91 | 23 | 6.05e-07 | **71** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |

**What this table says:** smallest-three uses 10–20 fewer bits than the integer quaternion at every ε. The integer quaternion's value is exact composition and application, not compactness.

### Interpretation

**Big-O.** Every method is O(1) per vector and O(1) per composition in fixed dimension 3. All differences are constant factors.

#### Statistically supported (paired 95% CI excludes 1)

- **Octahedral index compose vs double quaternion:** 4.89× faster (L1) and 4.75× (large).
- **Octahedral index compose vs double 3×3 matrix:** 7.60× faster (L1) and 7.80× (large). The CIs are narrow, about ±0.5%.
- **Octahedral index chain vs double matrix chain:** 1.55× faster (3.70 vs 5.73 ns per step).
- **int64 qmul chain vs double quaternion chain:** 1.24× faster (6.00 vs 7.44 ns per step). Integer multiply-add latency is lower than the chained FMA latency.
- **Octahedral array apply, double vs double matrix:** 1.39× faster in L1, and **1.08× [1.02, 1.17]** at 1M. The 1M advantage is supported but small.
- **Octahedral array apply, int32 vs float matrix, in L1:** 1.16× [1.11, 1.22].
- **Octahedral array apply vs double matrix:** int32 is 2.0–2.1× faster and float 1.8–1.9× faster, at both sizes. This mostly reflects halving the data width, not the octahedral structure.
- **Slower, also supported:**
  - generic per-vector octahedral apply: 0.69× (L1) and 0.52× (1M) of the float matrix's speed
  - int64 apply: 0.32× (L1) and 0.30× (1M) of the double matrix's speed, i.e. about 3.1–3.3× slower
  - double array apply vs float matrix: 0.73× and 0.55× (different data widths)

#### Not supported (CI includes 1)

- **Octahedral array apply, float vs float matrix:** 1.04× [0.99, 1.15] in L1 and 0.93× [0.88, 1.02] at 1M. This is a **tie**.
- **Octahedral array apply, int32 vs float matrix, at 1M:** 1.06× [0.95, 1.17].

#### Other observations

- **Perm/sign struct compose:** it is the slowest dependent chain (9.46 ns per step, about 0.6× the matrix chain). Its throughput is only about 1.1× a double quaternion. Use the packed index for composition.
- **Division by N:** converting int-quaternion output to double adds about 0.01 ns (0.4%) in L1: 2.793 vs 2.783 ns, with non-overlapping CIs. That is negligible here because the divides overlap with the integer multiplies.
- **Checked int64 apply:** 1.72× unchecked (4.78 vs 2.78 ns, L1).
- **Checked qmul:** about 9.1–9.4 ns, against 5.1 ns unchecked. The checked chain is 15.2 ns per step.
- **Bimodal 1M int64 rows.** The int64 apply rows at 1M stay bimodal even on this quieter machine: median 3.19 ns, CI [2.90, 3.86], min 2.87 ns. So v1.0's bimodality was not caused by the Lean build or the stray process; its cause (memory placement, core migration, or something else) was not isolated. The L1 figure, 2.78 ns with a CI of ±0.002, is the stable compute cost.

### Changes from v1.0

Statistics, Lean link and tests:
- **Statistics:** 10 processes instead of 5, bootstrap CIs, kernel order rotated per process, and same-process paired ratios with CIs.
- **Lean link:** new byte-for-byte C-to-Lean cross-check of `rotInt`, `qnorm` and `qmul` (and `ℍ[ℤ]` multiplication) on 108 cases, including the int64 boundaries, plus overflow detection for every case beyond int64.
- **Approximation bound:** the bound is now **2√2/K, machine-checked in Lean** (`round_rotation_frobenius`), replacing the paper-only 2√2·asin(1/K). The test asserts it, and also at small K (1.5–9).
- **New functions:** `pr_quat_norm_i128` and `pr_quat_matrix_i128` in `primerot.h`.

Changes to v1.0's claims:
- **int32 array apply vs float matrix at 1M:** v1.0 said 1.06–1.24× faster. That holds only in L1 (1.16×). **At 1M the difference is not statistically supported.**
- **Double array apply vs double matrix at 1M:** v1.0 called it "within noise". It is now **supported but small** (1.08×, CI [1.02, 1.17]).
- **Float array apply vs float matrix:** a tie, confirmed (not supported in either direction).
- **Composition speedups:** confirmed and slightly larger, 4.75–4.89× vs quaternion and 7.6–7.8× vs matrix. The latency results are confirmed.

### Overflow limits

This summarizes `primerot.h`. The bounds are derived by hand via Cauchy–Schwarz and are sufficient conditions unless marked iff. The C-to-Lean cross-check exercises them at the boundary.

| quantity | condition | example |
|---|---|---|
| norm N = a²+b²+c²+d² | `pr_quat_norm_checked`: 1 **iff** N ≤ INT64_MAX ≈ 9.22e18 | (3037000499,0,0,0) fits; (3037000500,0,0,0) and (2³¹,2³¹,0,0) do not |
| matrix M(q) (entries and intermediates ≤ N) | safe if N ≤ INT64_MAX; `pr_quat_matrix_checked` checks exactly that | — |
| apply M(q)·v, int64 (partial sums ≤ N·‖v‖₂) | safe if √3·N·V ≤ INT64_MAX (N·V ≤ 5.3e18) | K = 2¹⁰ → V ≤ 5e12; K = 2¹⁶ → V ≤ 1.2e9; K = 2²⁰ → V ≤ 4.8e6; K = 2²⁴ → V ≤ 1.8e4 |
| apply, `pr_imat_apply_i128` | safe for any int64 v if N ≤ INT64_MAX | √3·2¹²⁶ < 2¹²⁷ |
| norm and matrix, `pr_quat_norm_i128` / `pr_quat_matrix_i128` | exact if every \|component\| < 2⁶² | — |
| qmul (components and partial sums ≤ √(N(p)N(q))) | safe if N(p)·N(q) ≤ INT64_MAX; `pr_quat_mul_checked` returns 1 **iff** that holds | a product of n factors of norm ~K² fits if n·log₂K ≤ 31.5: K = 1000 → 3 factors; 2+k → 27 factors; K = 2¹⁶ → 1 factor |
| `pr_imat_apply_checked` | 1 iff no product or partial sum overflows in evaluation order (conservative) | — |
| octahedral layer on integers | coordinates > INT_MIN | — |
