# primerot — exact 3D rotations in C: tests, benchmarks, storage

Everything in this file comes from a single run set, produced on 2026-12-03:
- `python3 run_bench.py --procs 5`: tests, then 5 benchmark processes per optimization level
- `build/storage`: the storage table

The raw data is in `bench_results.csv`, `bench_summary.csv` and `storage_results.csv`.

## Files

| file | purpose |
|---|---|
| `primerot.h` | header-only C99 library: cube layer, integer quaternions, approximation, checked and `__int128` variants, overflow and reproducibility docs |
| `test_primerot.c` | correctness tests |
| `bench_primerot.c` | timing kernels; prints one CSV row per benchmark |
| `run_bench.py` | builds, tests (aborts on any failure), runs `--procs` processes per optimization level interleaved, writes `bench_results.csv` (per process) and `bench_summary.csv` (across processes), prints the tables |
| `storage_primerot.c` | bits per rotation vs. error; writes `storage_results.csv` |

## Setup

- **Machine:** Apple M3 (4 P-cores + 4 E-cores, 128 KB L1D per P-core, 16 MB L2), macOS 26 (Darwin 25.5).
- **Compiler:** Homebrew clang 19.1.6.
- **Build flags:** `-std=c99 -O2` and `-std=c99 -O3 -mcpu=native`, both with `-Wall -Wextra -Werror`.
- **Machine load:** the benchmarks are single-threaded, but the machine was not idle. Another agent's Lean build was using about one core throughout.
- **Disclosure about the previous version of this file:** a hung AddressSanitizer test process of mine (left over from my own earlier test loop) was busy-spinning on one core during the earlier benchmark runs. It was found and killed before this run set.

## Correctness

**Result: 624,026 checks, 0 failures.** `run_bench.py` builds and runs the tests before any timing and aborts on failure. The tests were also run separately with Homebrew clang 19 and Apple clang 15, at -O0, -O2 and -O3 -mcpu=native, each with `-fsanitize=undefined -fno-sanitize-recover=all`; all pass. They also build cleanly with `-Wall -Wextra -Werror -pedantic`. AddressSanitizer's runtime does not initialize on this machine, so it was not used.

What the tests cover:
- **Cube group.**
  - 24 distinct rotations, all with det +1. A brute-force pass over the 48 signed permutations finds exactly 24 with det +1.
  - Closure over all 576 products. `compose` equals the integer matrix product. Inverse equals the transpose.
  - The packed-index table and inverse table agree with `compose` and `inverse`.
  - Per-vector apply and the 24-loop array apply equal matrix × vector for int32, int64, float and double.
- **Python reference outputs.** All six cube test points of `prime_rotations.py` match: (1,0,0) Z-then-X → (0,0,1); (3,4,0) Z → (-4,3,0); and the other four. The 3-4-5 case works: q = 2+k gives M·(5,0,0) = (15,20,0) with N = 5, so the result is (3,4,0). 3+2k gives 5/13 and 12/13. 1+i, 1+j and 1+k give exactly 2·RX, 2·RY and 2·RZ. The Python factorization word multiplies to (−65,26,18,−40), N = 6825.
- **Quaternion identities.** 20,000 random pairs:
  - M(pq) = M(p)M(q), N(pq) = N(p)N(q), MᵀM = N²I, det M = N³
  - M(pq)v = M(p)(M(q)v), q·q* = N
  - checked results equal unchecked results; `__int128` results equal int64 results
- **Overflow checks.**
  - Norm, matrix and apply are each tested on both sides of their limits.
  - The product (2e9,2e9,0,0)² = (0, 8e18, 0, 0) has components that fit but a norm that does not; `pr_quat_mul_checked` rejects it.
  - Every successful checked product passes `pr_quat_matrix_checked` (20,000 random cases).
  - On 200,000 random, near-boundary and extreme inputs (components at ±2³¹, ±2⁶², INT64_MIN/MAX, zero factors), the fast `__int128` paths, the portable path, and an independent 128-bit evaluation of the exact criterion N(p)·N(q) ≤ INT64_MAX all agree.
  - A product of 27 factors 2+k fits (5²⁷ = 7.45e18); a product of 28 factors is rejected.
- **Approximation error.** Maximum over 2000 random axis-angles, Frobenius norm of the rotation-matrix error:

  | K | 1e1 | 1e2 | 1e3 | 1e4 | 1e5 | 1e6 | 1e7 | 1e8 |
  |---|---|---|---|---|---|---|---|---|
  | max err | 2.50e-1 | 2.48e-2 | 2.46e-3 | 2.49e-4 | 2.53e-5 | 2.40e-6 | 2.52e-7 | 2.69e-8 |
  | max err · K | 2.50 | 2.48 | 2.46 | 2.49 | 2.53 | 2.40 | 2.52 | 2.69 |

  - The 2.4–2.7/K figures are **maxima over these samples, in the Frobenius norm**. They are measurements, not a bound.
  - The test asserts err ≤ 2√2·asin(1/K) ≈ 2.83/K. That bound is **derived on paper** (rounding moves the scaled 4-vector by at most 1, so its direction moves by at most asin(1/K)). It is **not machine-checked**. The Lean development proves a weaker bound, 36/K per matrix entry.

**Benchmark sanity check before timing.**
- All double methods agree to 7e-10 absolute on |v| ≤ 1e6.
- The cube kernels equal the integer matrix exactly.
- The int-quaternion→double output equals the exact integer result ÷ N.
- The K = 1000 approximation is within 1.5e-3 relative of the exact rotation.

## Reproducibility

- **Integer layer:** qmul, norm, matrix, apply, and their checked and `__int128` variants are pure integer arithmetic. Given the same integer inputs and within the documented bounds, they are bit-reproducible on every platform.
- **Approximation:** `pr_quat_from_axis_angle` calls libm `sin`, `cos` and `sqrt`, which are not correctly rounded. When K·component lands near a half-integer, the rounded integer quaternion can differ across platforms or libm versions. To share an exact rotation, share the integer q, not the axis-angle.
- **Timings:** these are specific to this machine, compiler and system load.

## Benchmark method

**What each process measures.**
- **Timing:** for each row, 3 warm-up runs, then 15 timed runs, in ns per operation.
- **Statistics:** the process reports the median, mean, sample standard deviation and minimum of those 15 runs (`bench_results.csv`).
- **Repetition:** the binary is run as 5 separate processes per optimization level, interleaved (O2, O3, O2, …).

**How to read a table cell:** `median of the 5 medians ± std of the 5 medians / min of all mins / mean of the 5 means / median within-process std`. All values are ns per operation. A large ± with a small within-process std means one process was disturbed as a whole, usually by other load.

**Fairness.**
- All kernels, baselines included, take `restrict` pointers and are written so the compiler can vectorize them.
- Every kernel is `noinline`, and rotation parameters are read from `volatile`s, so nothing is constant-folded.
- Outputs go to memory and are folded into a checksum stored to a `volatile` sink after every run.

**Inputs.**
- **Vectors:** integer coordinates in [−1e6, 1e6], stored as float, double, int32 and int64.
- **Generic rotation:** axis (1,2,3), angle 0.7 rad. Its integer version is the K = 1000 approximation (939, 92, 183, 275), N = 999,299. The largest possible |Mv| is about 1.7e12, well inside int64.
- **Cube rotation:** index 13.

**Settings.**
- **apply / 1M:** 2²⁰ vectors in AoS layout with separate in/out arrays (12 MB per float array, 24 MB per double or int64 array).
- **apply / L1_2K:** 2048 vectors × 512 calls. Working set ≤ 96 KB for 8-byte types and 48 KB for 4-byte types, against a 128 KB L1D.
- **compose / L1_256:** C[i] = A[i]∘B[i] with **256 elements per array for every method**, repeated 4096×. The largest working set (3 arrays of double 3×3) is 54 KB; double and int64 quaternions are 24 KB; cube struct 4.5 KB; cube index 768 B. Everything is L1-resident.
- **compose / large_1M:** 2²⁰ elements per array for every method, one pass. Working sets are 216 MB (double matrix), 96 MB (double and int64 quaternion), 18 MB (cube struct) and 3 MB (cube index). The cube index set is the only one that fits in the 16 MB L2.
- **latency / chain_4080:** x = x∘R[i] for i = 0…4079, with every step depending on the previous one, repeated 257× (1,048,560 steps).
  - Double R are random rotation matrices or unit quaternions.
  - **int64 overflow control:** the factors have components in −2…2 and norm 1…5. After every 24 steps, x is replaced by ((x.a >> 63) | 1, 0, 0, 0), a unit quaternion that still depends on x, so the dependency chain is never broken and N ≤ 5²⁴ ≈ 6e16. The reset costs about 2 integer ops per 24 steps and is included in the time.

### Per-vector apply, 1M vectors (ns per vector)

| method | -O2 | -O3 -mcpu=native |
|---|---|---|
| a) float 3×3 matrix · vec | 0.498 ± 0.007 / 0.489 / 0.510 / 0.013 | 0.503 ± 0.008 / 0.488 / 0.518 / 0.009 |
| a) double 3×3 matrix · vec | 0.960 ± 0.032 / 0.938 / 0.988 / 0.052 | 0.973 ± 0.020 / 0.939 / 1.000 / 0.065 |
| b) double q v q* (literal, 2 Hamilton products) | 1.912 ± 0.057 / 1.896 / 1.978 / 0.092 | 1.938 ± 0.062 / 1.903 / 1.994 / 0.086 |
| b) double quaternion, optimized (t = 2u×v; v + wt + u×t) | 1.658 ± 0.012 / 1.641 / 1.686 / 0.072 | 1.666 ± 0.032 / 1.644 / 1.712 / 0.077 |
| c) double quaternion → matrix once, then apply | 0.969 ± 0.019 / 0.936 / 1.023 / 0.128 | 0.964 ± 0.050 / 0.938 / 1.012 / 0.089 |
| d) cube, float, generic per-vector `pr_cube_apply_f` | 0.909 ± 0.070 / 0.800 / 0.944 / 0.093 | 0.944 ± 0.088 / 0.802 / 0.972 / 0.106 |
| d) cube, double, generic per-vector | 1.252 ± 0.193 / 1.123 / 1.336 / 0.099 | 1.276 ± 0.064 / 1.125 / 1.286 / 0.121 |
| e) cube, int32, generic per-vector | 0.900 ± 0.136 / 0.795 / 0.944 / 0.070 | 0.918 ± 0.292 / 0.797 / 1.057 / 0.131 |
| d) cube, float, array apply (24 specialized loops) | 0.507 ± 0.076 / 0.484 / 0.562 / 0.048 | 0.532 ± 0.085 / 0.484 / 0.585 / 0.067 |
| d) cube, double, array apply | 0.822 ± 0.139 / 0.792 / 0.914 / 0.060 | 0.944 ± 0.169 / 0.796 / 0.986 / 0.062 |
| e) cube, int32, array apply | 0.432 ± 0.103 / 0.407 / 0.494 / 0.044 | 0.474 ± 0.072 / 0.406 / 0.527 / 0.056 |
| f) int-quaternion matrix, int64 (exact numerators) | 3.139 ± 0.927 / 2.885 / 3.582 / 0.251 | 3.476 ± 1.144 / 2.886 / 3.896 / 0.158 |
| f) same, then ÷N → double | 3.261 ± 0.675 / 2.896 / 3.564 / 0.276 | 3.491 ± 1.541 / 2.907 / 4.542 / 0.436 |
| f) same, overflow-checked | 4.743 ± 1.339 / 4.478 / 5.874 / 0.428 | 4.892 ± 1.760 / 4.446 / 6.085 / 0.763 |

### Per-vector apply, 2K vectors, L1-resident (ns per vector)

| method | -O2 | -O3 -mcpu=native |
|---|---|---|
| a) float 3×3 matrix · vec | 0.481 ± 0.168 / 0.454 / 0.698 / 0.026 | 0.501 ± 0.069 / 0.448 / 0.528 / 0.024 |
| a) double 3×3 matrix · vec | 0.917 ± 0.513 / 0.893 / 1.224 / 0.029 | 0.908 ± 0.141 / 0.892 / 0.967 / 0.030 |
| b) double q v q* (literal, 2 Hamilton products) | 1.868 ± 0.988 / 1.852 / 2.405 / 0.072 | 1.885 ± 0.050 / 1.852 / 1.934 / 0.076 |
| b) double quaternion, optimized (t = 2u×v; v + wt + u×t) | 1.614 ± 0.530 / 1.595 / 1.950 / 0.080 | 1.611 ± 0.035 / 1.595 / 1.636 / 0.010 |
| c) double quaternion → matrix once, then apply | 0.936 ± 0.161 / 0.895 / 1.016 / 0.046 | 0.940 ± 0.033 / 0.895 / 0.954 / 0.037 |
| d) cube, float, generic per-vector `pr_cube_apply_f` | 0.709 ± 0.115 / 0.702 / 0.789 / 0.030 | 0.708 ± 0.013 / 0.702 / 0.724 / 0.021 |
| d) cube, double, generic per-vector | 0.812 ± 0.157 / 0.799 / 0.921 / 0.042 | 0.814 ± 0.110 / 0.797 / 0.918 / 0.009 |
| e) cube, int32, generic per-vector | 0.711 ± 0.003 / 0.705 / 0.737 / 0.005 | 0.711 ± 0.097 / 0.704 / 0.780 / 0.008 |
| d) cube, float, array apply (24 specialized loops) | 0.502 ± 0.030 / 0.447 / 0.516 / 0.016 | 0.483 ± 0.031 / 0.450 / 0.516 / 0.026 |
| d) cube, double, array apply | 0.676 ± 0.036 / 0.560 / 0.683 / 0.020 | 0.668 ± 0.045 / 0.582 / 0.708 / 0.033 |
| e) cube, int32, array apply | 0.386 ± 0.078 / 0.254 / 0.406 / 0.031 | 0.424 ± 0.043 / 0.331 / 0.426 / 0.014 |
| f) int-quaternion matrix, int64 (exact numerators) | 2.796 ± 0.038 / 2.776 / 2.866 / 0.029 | 2.813 ± 0.281 / 2.779 / 2.980 / 0.078 |
| f) same, then ÷N → double | 2.813 ± 0.019 / 2.786 / 2.853 / 0.025 | 2.809 ± 0.081 / 2.787 / 2.858 / 0.038 |
| f) same, overflow-checked | 4.801 ± 0.049 / 4.718 / 4.848 / 0.093 | 4.442 ± 0.175 / 4.396 / 4.554 / 0.078 |

### Composition throughput, L1-resident (256 elements per array for every method) (ns per composition)

| method | -O2 | -O3 -mcpu=native |
|---|---|---|
| double 3×3 matrix | 3.858 ± 0.782 / 3.830 / 4.213 / 0.028 | 3.846 ± 0.275 / 3.831 / 3.983 / 0.027 |
| double quaternion | 2.409 ± 0.653 / 2.401 / 2.695 / 0.004 | 2.413 ± 0.236 / 2.403 / 2.544 / 0.020 |
| cube, perm/sign struct | 2.121 ± 0.584 / 2.102 / 2.375 / 0.012 | 2.099 ± 0.237 / 2.078 / 2.221 / 0.019 |
| cube, packed index (24×24 table) | 0.518 ± 0.084 / 0.507 / 0.556 / 0.003 | 0.503 ± 0.073 / 0.501 / 0.538 / 0.004 |
| int64 qmul | 5.139 ± 0.124 / 5.095 / 5.290 / 0.073 | 5.157 ± 0.309 / 5.096 / 5.296 / 0.071 |
| int64 qmul, checked (incl. product norm) | 9.137 ± 0.022 / 8.975 / 9.234 / 0.053 | 8.846 ± 0.957 / 8.807 / 9.451 / 0.123 |

### Composition throughput, large (2²⁰ elements per array for every method) (ns per composition)

| method | -O2 | -O3 -mcpu=native |
|---|---|---|
| double 3×3 matrix | 4.021 ± 0.306 / 3.980 / 4.320 / 0.333 | 4.045 ± 0.777 / 3.974 / 4.596 / 0.127 |
| double quaternion | 2.449 ± 0.400 / 2.411 / 2.890 / 0.134 | 2.459 ± 0.287 / 2.405 / 2.684 / 0.176 |
| cube, perm/sign struct | 2.255 ± 0.947 / 2.228 / 2.776 / 0.069 | 2.271 ± 0.482 / 2.221 / 2.509 / 0.068 |
| cube, packed index (24×24 table) | 0.511 ± 0.263 / 0.507 / 0.788 / 0.004 | 0.509 ± 0.139 / 0.506 / 0.597 / 0.006 |
| int64 qmul | 5.197 ± 1.058 / 5.107 / 6.020 / 0.062 | 5.287 ± 1.465 / 5.099 / 8.137 / 0.278 |
| int64 qmul, checked (incl. product norm) | 9.438 ± 1.493 / 9.278 / 10.175 / 0.226 | 9.252 ± 2.059 / 9.027 / 11.059 / 0.162 |

### Composition latency, dependent chain x = x∘R[i] (ns per step)

| method | -O2 | -O3 -mcpu=native |
|---|---|---|
| double 3×3 matrix | 5.733 ± 0.153 / 5.715 / 5.836 / 0.026 | 5.730 ± 1.360 / 5.713 / 6.384 / 0.035 |
| double quaternion | 7.462 ± 0.187 / 7.409 / 7.558 / 0.054 | 7.427 ± 1.492 / 7.408 / 8.107 / 0.034 |
| cube, perm/sign struct | 9.530 ± 0.228 / 8.927 / 9.651 / 0.147 | 9.455 ± 0.044 / 9.437 / 9.550 / 0.062 |
| cube, packed index (24×24 table) | 3.707 ± 0.151 / 2.665 / 3.724 / 0.084 | 3.697 ± 0.147 / 3.077 / 3.912 / 0.011 |
| int64 qmul | 6.094 ± 0.204 / 5.978 / 6.210 / 0.065 | 6.003 ± 0.031 / 5.981 / 6.038 / 0.029 |
| int64 qmul, checked (incl. product norm) | 15.332 ± 0.513 / 15.184 / 15.634 / 0.183 | 15.275 ± 0.116 / 15.087 / 15.317 / 0.090 |

### Speedups against the `restrict` baselines (ratio of median-of-medians)

| comparison (baseline time ÷ cube time; >1 = cube faster) | setting | -O2 / -O3 native |
|---|---|---|
| cube array float vs float matrix | 1M | 0.98× / 0.95× |
| cube array float vs float matrix | L1_2K | 0.96× / 1.04× |
| cube array int32 vs float matrix | 1M | 1.15× / 1.06× |
| cube array int32 vs float matrix | L1_2K | 1.24× / 1.18× |
| cube array double vs double matrix | 1M | 1.17× / 1.03× |
| cube array double vs double matrix | L1_2K | 1.36× / 1.36× |
| cube generic float vs float matrix | 1M | 0.55× / 0.53× |
| cube generic float vs float matrix | L1_2K | 0.68× / 0.71× |
| cube generic double vs double matrix | 1M | 0.77× / 0.76× |
| cube generic double vs double matrix | L1_2K | 1.13× / 1.11× |
| cube index compose vs double quaternion | L1_256 | 4.65× / 4.79× |
| cube index compose vs double quaternion | large_1M | 4.79× / 4.83× |
| cube index compose vs double matrix | L1_256 | 7.45× / 7.64× |
| cube index compose vs double matrix | large_1M | 7.87× / 7.94× |
| cube struct compose vs double quaternion | L1_256 | 1.14× / 1.15× |
| cube struct compose vs double matrix | L1_256 | 1.82× / 1.83× |
| cube index chain vs double matrix chain | chain_4080 | 1.55× / 1.55× |
| cube index chain vs double quaternion chain | chain_4080 | 2.01× / 2.01× |
| cube struct chain vs double matrix chain | chain_4080 | 0.60× / 0.61× |
| int64 qmul vs double quaternion (throughput, L1) | L1_256 | 0.47× / 0.47× |
| int64 qmul chain vs double quaternion chain | chain_4080 | 1.22× / 1.24× |
| int64 apply vs double matrix (L1) | L1_2K | 0.33× / 0.32× |
| int64 apply vs float matrix (L1) | L1_2K | 0.17× / 0.18× |

## Storage vs. error

Error is the **maximum Frobenius error of the rotation matrix over 10,000 random rotations**, uniform on SO(3) with a fixed seed. Run `build/storage`; the output is `storage_results.csv`.

How each encoding is counted:
- **(a) Integer quaternion.** q = round(K·q̂), with K known to the decoder, so |components| ≤ K.
  - *Signed:* 4 × (ceil(log₂(K+1)) + 1) bits, the minimum two's-complement width that holds [−K, K]. The formula ceil(log₂K + 1) + 1 in the review brief gives one bit more per component except when K is a power of two.
  - *Canonical:* use q ~ −q to make a ≥ 0, then store 4 magnitudes plus 3 sign bits: 4·ceil(log₂(K+1)) + 3.
  - *How K is chosen:* bisection, then an exhaustive downward scan. All K ≤ 5000 are checked; above that, the window [0.95K*, K*) is scanned, capped at 3000 values. The scan is needed because the maximum error is not strictly monotone in K. A smaller K outside the scanned window cannot be ruled out.
- **(b) Smallest-three.**
  - Flip q so its largest-magnitude component is positive, drop that component, and record which one it was in 2 bits.
  - Quantize the other three uniformly to b bits on [−1/√2, 1/√2], using 2^b levels that include both endpoints.
  - Reconstruct the dropped component as √(1 − Σ). Total 3b + 2 bits; b is the smallest value that meets ε.
- **(c) float32 quaternion:** 128 bits; the rotation is M(q)/|q|² computed from the stored floats.
- **(d) Cube index:** 5 bits. Exact, but **only for the 24 cube rotations**; it is not a general encoding.

| ε (max Frobenius error) | (a) int-quat K | its max err | (a) bits, signed | (a) bits, canonical q~−q | (b) smallest-three b | its max err | (b) bits = 3b+2 | (c) float32 quat | (d) cube index |
|---|---|---|---|---|---|---|---|---|---|
| 1e-02 | 256 | 1.00e-02 | 40 | 39 | 9 | 9.80e-03 | **29** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |
| 1e-03 | 2550 | 1.00e-03 | 52 | 51 | 13 | 5.54e-04 | **41** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |
| 1e-04 | 25214 | 9.91e-05 | 64 | 63 | 16 | 7.75e-05 | **50** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |
| 1e-05 | 257601 | 9.99e-06 | 76 | 75 | 19 | 9.74e-06 | **59** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |
| 1e-06 | 2643022 | 9.81e-07 | 92 | 91 | 23 | 6.05e-07 | **71** | 128 (err 1.3e-07) | 5 (exact, 24 rotations only) |

What this table says:
- **Smallest-three beats the integer quaternion at every ε,** by 10–20 bits per rotation: 29 vs 39 bits at 1e-2, 71 vs 91 bits at 1e-6.
- **The integer quaternion's advantage is not compactness.** It is exact composition and exact application, both in integer arithmetic.
- **float32 costs 128 bits** for about 1.3e-7 error. The 71-bit smallest-three encoding already reaches 6e-7.

## Interpretation

**Big-O.** Every method is O(1) per vector and O(1) per composition in fixed dimension 3. All differences are constant factors, up to roughly 8× here.

### Where the cube layer wins, against fair `restrict` baselines

- **Composition, packed index.** One lookup in a 576-byte table: **0.51 ns** throughput. That is:
  - **4.7–4.8× faster than a double quaternion product**
  - **7.5–7.9× faster than a double 3×3 matrix product**

  These ratios hold in both the L1-resident and the large setting, so this kernel is compute-bound, not memory-bound. In a dependent chain the packed index takes 3.7 ns per step: **1.55× faster than a matrix chain and 2.0× faster than a quaternion chain.** The 3.7 ns is load latency plus the ×24 index arithmetic.
- **Apply, double vectors.** The array apply is **1.36× faster** than a double matrix in L1. In the 1M setting it is 1.03–1.17× faster, depending on optimization level, within the noise.
- **Apply, int32 vs float matrix:** 1.06–1.24× faster.
- **Apply, float vs float matrix:** a **tie** (0.95–1.04×). Both kernels appear limited by load, store and deinterleave throughput, not arithmetic.

### Where the cube layer does not win

- **Generic per-vector apply** (`pr_cube_apply_*`, runtime indices): it does not vectorize. It is **1.4–1.9× slower than the float matrix**. Against the double matrix it is slower at 1M and slightly faster in L1.
- **Perm/sign struct compose:** only 1.14× faster than a double quaternion in throughput. In a dependent chain it is the slowest method measured, at **9.5 ns per step (0.6× the matrix chain)**, because each step is a chain of dependent byte loads. Use the packed index for composition.

### Where the integer-quaternion layer loses

- **Apply:** 2.8 ns per vector in L1, **3.0× a double matrix and 5.8× a float matrix.** These are scalar 64-bit multiplies; NEON has no 64×64-bit integer vector multiply. The 1M rows have a large across-process spread (±0.7–1.8 ns). In-cache 2.8 ns is the stable figure.
- **Division by N:** converting to a double output costs **no measurable extra** here (2.81 vs 2.80 ns in L1). The divides overlap with the integer multiplies; in a loop that is not already multiply-bound they would show up.
- **Checked apply:** about 4.4–4.8 ns, **1.6–1.7× unchecked**.
- **Composition throughput:** int64 qmul is 5.1 ns, **2.1× slower than a double quaternion product**. Checked qmul, which now also checks the product norm, is 8.8–9.4 ns.
- **Composition latency:** int64 qmul is *faster* than a double quaternion chain, 6.0–6.1 vs 7.4–7.5 ns, because integer multiply-add latency is lower than the chained FMA latency. The checked version is 15.3 ns per step.
- **Integer size:** N multiplies with every factor. At K = 1000 only a product of 3 factors fits in int64; with 2+k, a product of 27. Beyond that you need `__int128`, bignums, or re-approximation, which gives up exactness.
- **Storage:** 10–20 more bits than smallest-three at equal error.

### What the integer layer buys

- **Exactness:** rotated vectors are exact (integer numerator over N), with no drift under composition.
- **Reproducibility:** results are bit-reproducible for given integer inputs.
- **Exact equality testing:** you can test exactly whether two rotation sequences are equal.

## Changes from the previous version of this file

- **Fair baselines:** all baseline kernels now use `restrict`, and the double matrix×matrix baseline is 3.85 ns (it was 5.34). So cube-index compose vs matrix is **7.5–7.9×, not the ~10× claimed before.** Against the double quaternion it is 4.7–4.8× (was 4.4×).
- **Composition settings:** the earlier "4096-element" composition was not L1-resident for the matrix and quaternion kernels. It is replaced by an equal L1-resident setting (256 elements, ≤ 54 KB) and an equal large setting (2²⁰ elements). Results barely differ between the two.
- **New latency benchmark:** it shows the struct-form cube compose is the slowest in a dependent chain, and int64 qmul beats the double quaternion chain.
- **`pr_quat_mul_checked` semantics:** it now returns 1 **iff N(p)·N(q) ≤ INT64_MAX**, so a successful result is always safe for `pr_quat_matrix`. Previously a product with fitting components but an overflowing norm was accepted. With an `__int128` fast path it costs about 9 ns; the earlier unchecked-norm version was 8.5 ns.
- **Wording:** overflow wording now distinguishes "safe if" (sufficient conditions) from the exact "iff" conditions of the checked functions, and says "a product of n factors" instead of "n compositions".
- **Spread:** every row now reports spread, both within each process and across processes.

## Overflow limits

This summarizes `primerot.h`. The bounds are derived by hand via Cauchy–Schwarz and are sufficient conditions unless marked iff.

| quantity | condition | example |
|---|---|---|
| norm N = a²+b²+c²+d² | `pr_quat_norm_checked`: 1 **iff** N ≤ INT64_MAX ≈ 9.22e18 | K ≤ ~3.0e9 |
| matrix M(q) (entries and intermediates ≤ N) | safe if N ≤ INT64_MAX; `pr_quat_matrix_checked` checks exactly that | — |
| apply M(q)·v, int64 (partial sums ≤ N·‖v‖₂) | safe if √3·N·V ≤ INT64_MAX (N·V ≤ 5.3e18) | K = 2¹⁰ → V ≤ 5e12; K = 2¹⁶ → V ≤ 1.2e9; K = 2²⁰ → V ≤ 4.8e6; K = 2²⁴ → V ≤ 1.8e4 |
| apply, `pr_imat_apply_i128` | safe for any int64 v if N ≤ INT64_MAX | √3·2¹²⁶ < 2¹²⁷ |
| qmul (components and partial sums ≤ √(N(p)N(q))) | safe if N(p)·N(q) ≤ INT64_MAX; `pr_quat_mul_checked` returns 1 **iff** that holds | a product of n factors of norm ~K² fits if n·log₂K ≤ 31.5: K = 1000 → 3 factors; 2+k → 27 factors; K = 2¹⁶ → 1 factor |
| `pr_imat_apply_checked` | 1 iff no product or partial sum overflows in evaluation order (conservative) | — |
| cube layer on integers | coordinates > INT_MIN | — |
