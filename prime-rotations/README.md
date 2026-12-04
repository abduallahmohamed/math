# Rotations Have Prime Factors

**A machine-checked exact arithmetic for 3D rotations.**

*Authors: Abduallah Mohamed, Claude (Anthropic), Gemini (Google). See the author-contributions section of the paper (`paper/main.tex`).*

Every rotation with rational entries is a product of *prime rotations*. These are the rotations
of integer quaternions of prime norm. The factorization is unique up to unit migration (for odd
primes, in a fixed prime order). This repository contains:

| Path | What |
|---|---|
| `lean/PrimeRotations/` | Lean 4 + Mathlib formalization. No `sorry`; only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). |
| `primerot/` | Header-only C99 library: exact rotations, the octahedral (24-element cube) fast path, overflow-checked integer layer, tests and benchmarks. |
| `prime_rotations.py` | Python reference implementation. |

## Formally verified (Lean 4)

- **Octahedral layer** (`Cube.lean`): signed permutations; exactly 24 have det = 1 and form a group. The O(1) `apply` equals the matrix product; quarter turns are non-commuting.
- **Integer-quaternion rotations** (`Quat.lean`): `MᵀM = N²·I` and `det M = N³`; composition is a homomorphism, `M(pq) = M(p)M(q)`; `M/N ∈ SO(3,ℚ)`. Quarter turns come from the norm-2 quaternions `1+i`, `1+j`, `1+k`.
- **Prime factorization** (`Factor.lean`): every primitive integer quaternion is `π₁⋯π_k·u`, with each `N(πᵢ)` prime and `u` a unit. Hence every such rotation is a product of prime rotations times the identity or a half-turn.
- **Uniqueness** (`Unique.lean`): for odd primes in a fixed order, the factorization is unique up to unit migration.
- **Every rational rotation** (`Surj.lean`): every R ∈ SO(3,ℚ) equals `rotRat` of an integer quaternion. Hence every rational rotation is a product of prime rotations times a unit rotation (`SO3_eq_prod_prime_rotations`).
- **Approximation** (`Approx.lean`): rounding K·u for a unit quaternion u (K ≥ 2) gives an exact rational rotation within 36/K of the target in every matrix entry. Tests measure about 2.5/K; the proved constant is not tight.
- **Counting** (`Count3.lean`): for an odd prime p, there are exactly 8(p+1)·p^(k−1) primitive integer quaternions of norm p^k, i.e. (p+1)·p^(k−1) prime rotations of word length k up to units.

## Engineering results (Apple M3, clang -O2)

| Operation | ns |
|---|---|
| Compose: cube rotation (24×24 table) | **0.54** |
| Compose: double quaternion | 2.39 |
| Compose: double 3×3 matrix | 5.34 |
| Apply: cube layer, int32 (array) | **0.44** |
| Apply: float 3×3 matrix | 0.55 |
| Apply: exact integer quaternion (int64) | 2.81 |

So, measured on this machine:
- **Cube-rotation composition** is 4–10× faster than the float alternatives, and exact.
- **The exact integer layer** is about 3× slower than a double matrix. In exchange it is bit-reproducible on every machine and does not drift.
- **No asymptotic speedup:** every method is O(1) per vector, so all gains are constant factors.

See `primerot/RESULTS.md` for the full numbers.

## Prior work

- The factorization theory of integer quaternions is classical: Lipschitz, Hurwitz and Pall.
- Prime-norm rotations as generators come from Lubotzky–Phillips–Sarnak and the "golden gates" of Parzanchevski–Sarnak.
- This project's contribution is the mechanized proofs and the engineering library.

## Build

```bash
cd lean/PrimeRotations && lake exe cache get && lake build
cd primerot && clang -std=c99 -O2 test_primerot.c -lm -o test && ./test
```
