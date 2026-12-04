# primerot — exact 3D rotations in C: test and benchmark results

Files:
- `primerot.h`: header-only C99 library (cube layer, integer quaternions, approximation, overflow-checked and `__int128` variants)
- `test_primerot.c`: correctness tests
- `bench_primerot.c`: microbenchmarks

Machine: Apple M3 (4 P-cores + 4 E-cores, 128 KB L1D per P-core, 16 MB L2), macOS 26 (Darwin 25.5).
Compiler: Homebrew clang 19.1.6 (`/opt/homebrew/opt/llvm/bin/clang`).

```
clang -std=c99 -O2               bench_primerot.c -o bench -lm
clang -std=c99 -O3 -mcpu=native  bench_primerot.c -o bench -lm
```

## Correctness (run before benchmarking)

`test_primerot.c` passes: **624,021 checks, 0 failures**. It was built with Homebrew clang 19 and Apple clang 15, at -O0, -O2 and -O3 -mcpu=native, each with `-fsanitize=undefined -fno-sanitize-recover=all`. It also builds cleanly with `-Wall -Wextra -Werror -pedantic`. AddressSanitizer could not be used: its runtime fails to initialize on this machine, for reasons unrelated to this code.

What the tests cover:
- **Cube group.** All 24 rotations are valid and distinct, with det = +1. A brute-force pass over the 48 signed permutations finds exactly 24 with det = +1. Index↔struct round-trips for all 24.
- **Closure.** All 576 products land in the group. `compose` equals the integer matrix product. Inverse equals the transpose, and `compose(r, inverse(r))` is the identity. The packed-index 24×24 table and the inverse table agree with `compose` and `inverse`. RX·RY ≠ RY·RX.
- **Apply.** For every rotation and every type (int32, int64, float, double), per-vector apply and array apply (specialized loops) equal matrix × vector.
- **Python reference outputs.** All six cube test points match `prime_rotations.py`: (1,0,0) Z-then-X → (0,0,1); (3,4,0) Z → (-4,3,0); (0,0,5) Z → (0,0,5); (1,0,1) Z → (0,1,1); (0,0,5) X-then-Y → (0,-5,0); (0,0,5) Y-then-X → (5,0,0). The two-step cases also match when the two rotations are composed first.
- **Quaternion examples from the Python file.** The 3-4-5 rotation q = 2+k gives M·(5,0,0) = (15,20,0) with N = 5, so the result is (3,4,0) with exact division. 3+2k gives 5/13 and 12/13. 1+i, 1+j and 1+k give exactly 2·RX, 2·RY and 2·RZ. The Python factorization word multiplies to (-65,26,18,-40), N = 6825.
- **20,000 random quaternion pairs**, with components up to 10 and up to 3000:
  - M(pq) = M(p)M(q)
  - N(pq) = N(p)N(q)
  - MᵀM = N²I
  - det M = N³
  - M(pq)v = M(p)(M(q)v)
  - q·q* = N
  - checked results equal unchecked results; `__int128` results equal int64 results
- **Overflow detection.** Each checked function is tested on both sides of its limit:
  - norm near 9e18: accepted; above INT64_MAX: rejected
  - matrix: rejected when the norm overflows
  - apply: rejected when 3·N·V overflows
  - qmul: rejected when the components overflow
  - 27 successive multiplications by 2+k fit (5²⁷ = 7.45e18); the 28th is rejected
  - `__int128` apply on extreme int64 vectors works
- **Approximation error shrinks like 1/K.** Max Frobenius error over 2000 random axis-angles:

  | K | 1e1 | 1e2 | 1e3 | 1e4 | 1e5 | 1e6 | 1e7 | 1e8 |
  |---|---|---|---|---|---|---|---|---|
  | max err | 2.50e-1 | 2.48e-2 | 2.46e-3 | 2.49e-4 | 2.53e-5 | 2.40e-6 | 2.52e-7 | 2.69e-8 |
  | err·K | 2.50 | 2.48 | 2.46 | 2.49 | 2.53 | 2.40 | 2.52 | 2.69 |

  err·K is constant, so the error is Θ(1/K). Every case is within the bound 2√2·asin(1/K) ≈ 2.83/K (derived on paper, checked by the tests; Lean proves the weaker entrywise bound 36/K, `round_rotation_error`), and the test asserts that bound.

The benchmark also runs its own sanity check before timing:
- All double methods (matrix, literal sandwich, optimized sandwich, quaternion→matrix) agree to 7e-10 absolute on |v| ≤ 1e6.
- The cube kernels match the integer matrix exactly.
- The int-quaternion→double kernel equals the exact integer result divided by N.
- The K = 1000 approximation is within 1.5e-3 relative of the exact rotation.

## Benchmark method

- **Per-vector apply.** Each kernel runs on arrays of 2²⁰ = 1,048,576 vectors, stored array-of-structs (x,y,z adjacent), with separate input and output arrays. The 1M float arrays are 12 MB each; the int64 arrays are 24 MB each.
- **L1-resident column.** The same kernels also run on a 2048-vector array repeated 512 times, which isolates compute cost from memory traffic.
- **Composition.** `C[i] = A[i] ∘ B[i]` over 4096-element arrays, repeated 256 times (1M compositions per run).
- **Preventing optimization-away.** Kernels are `noinline`, and every rotation parameter is read from a `volatile`, so nothing is constant-folded. Outputs are stored to memory and folded into a checksum written to a `volatile` sink after every run.
- **Timing.** 3 warm-up runs, then the median of 15 timed runs gives one measurement. The whole binary was run 5 times at each optimization level. The table shows the median of those 5 medians, with the min–max range in parentheses.
- **Test inputs.** Vector coordinates are integers in [-1e6, 1e6]; the same values are used as float, double, int32 and int64. The generic rotation is axis (1,2,3), angle 0.7 rad. The integer quaternion is its K = 1000 approximation (939, 92, 183, 275), N = 999,299. The cube rotation is index 13.

### Per-vector apply (ns per vector, median of 5 runs, range in parentheses)

| method | -O2, 1M vectors | -O2, 2K (L1) | -O3 -mcpu=native, 1M | -O3 -mcpu=native, 2K (L1) |
|---|---|---|---|---|
| a) float 3×3 matrix · vec | 0.49 (0.49–0.51) | 0.50 (0.46–0.56) | 0.50 (0.49–0.51) | 0.54 (0.46–0.66) |
| a) double 3×3 matrix · vec | 0.96 (0.95–1.01) | 0.90 (0.90–1.05) | 0.97 (0.95–0.97) | 1.03 (0.90–1.06) |
| b) double quaternion sandwich q v q* (literal, 2 Hamilton products) | 1.91 (1.91–2.21) | 1.86 (1.86–1.86) | 1.92 (1.91–1.93) | 2.14 (1.86–2.15) |
| b) double quaternion rotate (optimized: t = 2u×v, v + wt + u×t) | 1.67 (1.65–1.92) | 1.60 (1.60–1.60) | 1.66 (1.65–1.68) | 1.60 (1.60–1.85) |
| c) double quaternion → matrix once, then matrix apply | 0.95 (0.95–1.31) | 0.94 (0.92–1.05) | 0.96 (0.95–0.97) | 0.98 (0.92–1.05) |
| d) cube, float, generic per-vector `pr_cube_apply_f` | 0.88 (0.88–1.20) | 0.75 (0.75–0.75) | 0.88 (0.88–0.88) | 0.75 (0.75–0.86) |
| d) cube, double, generic per-vector | 1.29 (1.25–1.84) | 0.83 (0.82–0.95) | 1.35 (1.18–1.38) | 0.83 (0.82–0.95) |
| e) cube, int32, generic per-vector | 0.88 (0.87–1.39) | 0.74 (0.73–0.85) | 0.87 (0.86–1.01) | 0.74 (0.73–0.84) |
| d) cube, float, array apply (24 specialized loops) | 0.50 (0.49–0.78) | 0.49 (0.45–0.56) | 0.50 (0.49–0.57) | 0.47 (0.46–0.58) |
| d) cube, double, array apply | 0.83 (0.81–1.28) | 0.71 (0.68–0.90) | 0.87 (0.82–1.07) | 0.77 (0.68–0.91) |
| e) cube, int32, array apply | 0.48 (0.41–0.72) | 0.48 (0.44–0.56) | 0.43 (0.42–0.57) | 0.45 (0.37–0.50) |
| f) int-quaternion matrix, int64 vectors (exact numerators) | 3.31 (2.86–4.67) | 2.81 (2.80–3.23) | 2.87 (2.85–3.90) | 2.80 (2.80–2.81) |
| f) same, then ÷N → double output | 3.45 (2.93–4.79) | 2.79 (2.79–3.22) | 3.31 (2.91–4.72) | 2.79 (2.79–2.79) |
| f) same, overflow-checked | 5.74 (4.64–6.20) | 4.78 (4.76–5.35) | 5.76 (4.62–6.22) | 4.60 (4.41–4.62) |

### Composition (ns per composition, median of 5 runs)

| method | -O2 | -O3 -mcpu=native |
|---|---|---|
| double 3×3 matrix × matrix (unrolled) | 5.34 (5.33–5.35) | 5.34 (5.33–5.34) |
| double quaternion × quaternion | 2.40 (2.39–2.40) | 2.39 (2.39–2.40) |
| cube compose, perm/sign struct | 2.36 (2.33–2.36) | 2.35 (2.34–2.35) |
| cube compose, packed index (24×24 table) | 0.54 (0.53–0.54) | 0.53 (0.53–0.54) |
| int64 qmul | 5.09 (5.09–5.10) | 5.10 (5.09–5.13) |
| int64 qmul, checked | 8.50 (8.42–8.51) | 8.80 (8.69–8.82) |

### Noise

- **1M-vector int64 rows.** These are bimodal at both optimization levels: a run lands near 2.85 ns or near 4.7 ns. The 48 MB int64 working set does not fit in cache, and the slow mode is probably memory or core-scheduling interference from other load on the machine. I did not isolate the cause. The L1 column is the stable compute cost: 2.8 ns.
- **L1 -O3 column.** A few cells, such as float matrix 0.54 and double matrix 1.03, also show wider ranges, from the same kind of interference.
- **O2 vs O3.** -O2 and -O3 -mcpu=native are essentially indistinguishable for every kernel. -mcpu=native buys nothing measurable here.

## Interpretation

**Big-O.** Every method is O(1) per vector in fixed dimension 3, and O(1) per composition. All differences below are constant factors, usually under 6×. Nothing here changes asymptotic complexity.

### Where the cube layer wins, and by how much

- **Composition, packed-index form.** Composing is one 576-byte table lookup: 0.54 ns. That is **4.4× faster than a double quaternion product** (2.40 ns) and **~10× faster than a double 3×3 matrix product** (5.34 ns). The result is exact and never accumulates drift or needs renormalizing.
- **Composition, perm/sign struct form.** 2.36 ns, about the same as a double quaternion product. The byte-level index arithmetic is not cheap. Use the packed index if composition speed matters.
- **Applying to double vectors.** The specialized array apply is **~10–20% faster** than a double matrix (L1: 0.71 vs 0.90 ns at -O2).
- **Applying to float or int32.** The specialized array apply roughly **ties** the float matrix: 0.43–0.50 vs 0.49–0.54 ns, within noise. The likely reason is that both kernels are limited by load, store and deinterleave throughput (about 2 cycles per vector here), not arithmetic. Removing the 9 multiply-adds therefore saves little. The cube does have qualitative advantages: the result is bit-exact, it works on integers without widening, and it cannot overflow except when negating INT_MIN.
- **Applying with the generic per-vector function.** `pr_cube_apply_*` uses runtime permutation indices and does not vectorize. It is **~1.5–1.8× slower than the vectorized float matrix** (0.75–0.88 vs ~0.50 ns). "Data movement only" is not automatically fast. It only pays off when the permutation is a compile-time constant, which is why `pr_cube_apply_array_*` dispatches once to 24 specialized loops.

### Where the integer-quaternion layer loses

- **Apply cost.** Applying M(q) to int64 vectors costs 2.8 ns per vector, compute-bound. That is **~2.9× a double matrix** and **~5.7× a float matrix**. NEON has no 64×64-bit integer vector multiply, so this is 9 scalar `mul`s per vector, and the int64 data is twice the size of float.
- **Overflow checks.** The checked variant adds ~65% (4.6–4.8 ns).
- **Division by N.** Getting a float output (exact integer result ÷ N) cost **no measurable extra** in this throughput loop: 2.79 vs 2.80 ns. The three divisions overlap with the integer multiplies. In a loop that was not already multiply-bound, the divides would show up.
- **Composition.** int64 qmul is 5.1 ns, **2.1× a double quaternion product**. Checked qmul is 8.5–8.8 ns.
- **Integer size grows.** Each exact composition multiplies N. With K = 1000, only **3** compositions fit in int64; with 2+k (norm 5), only 27. Beyond that you need `__int128`, bignums, or re-approximation, which gives up exactness.

### What the integer layer buys

The rotated vector is exact: an integer numerator over N. It is bit-reproducible across machines and compilers, has no drift under repeated composition, and lets you test whether two rotation sequences are equal exactly. Approximating an arbitrary rotation costs a 2.83/K error bound, measured at ~2.5/K.

## Overflow limits (summary of the header documentation)

All bounds come from Cauchy–Schwarz and are proven in the header comment.

| quantity | safe iff | example |
|---|---|---|
| norm N = a²+b²+c²+d² | N ≤ INT64_MAX ≈ 9.22e18 | K ≤ ~3.0e9 |
| matrix M(q): entries and intermediates ≤ N | same as norm | — |
| apply M(q)·v (int64): partial sums ≤ N·‖v‖₂ | √3·N·V ≤ INT64_MAX, i.e. N·V ≤ 5.3e18 | K = 2¹⁰ → V ≤ 5e12; K = 2¹⁶ → V ≤ 1.2e9; K = 2²⁰ → V ≤ 4.8e6; K = 2²⁴ → V ≤ 1.8e4 |
| apply with `pr_imat_apply_i128` | N ≤ INT64_MAX; any int64 v | √3·2¹²⁶ < 2¹²⁷ |
| qmul: components and partial sums ≤ √(N(p)N(q)) | N(p)·N(q) ≤ INT64_MAX | n compositions of norm ~K²: n·log₂K ≤ 31.5 (K = 1000 → 3; 2+k → 27) |
| cube on integers | coordinates > INT_MIN | — |

The unchecked functions do not check these limits. `*_checked` variants return 0 on overflow and never overflow internally. `pr_quat_mul_i128` composes two int64-norm quaternions into 128-bit components.
