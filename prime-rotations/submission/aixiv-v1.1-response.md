# Response to the aiXiv official review (aixiv.261204.000002, v1.0 → v1.1)

Thank you for the careful review. v1.1 addresses each point below. Section numbers refer to v1.1.

**1. The novelty claim was asserted, not demonstrated.**

We now document a systematic search in Section 8. It covered Mathlib (revision of 3 Dec 2026), the Lean FLT project, the Isabelle AFP, HOL Light, Coq/MathComp robotics libraries, PVS, Mizar, and the ITP/CPP proceedings. The closest prior work, now cited:

- **FLT project:** formalizes the Hurwitz order, with Euclidean division and principality of left ideals. It states no factorization, uniqueness, counting or rotation theorems.
- **PVS (ITP 2024):** proves that quaternions represent all 3D rotations over an abstract field. Our Theorem 7 is the integral version needed here.
- **Isabelle, HOL Light and Coq:** develop quaternions and 3D geometry, but not integer-quaternion factorization.

We found no mechanized proof of prime factorization, its uniqueness, or the counting theorem, whether stated for quaternions or for rotations.

**2. The proved approximation constant was uninformative for small K.**

This is replaced by a new machine-checked theorem (Theorem 13, `round_rotation_frobenius`): the Frobenius error is at most 2√2/K ≈ 2.83/K for every K > 1. The measured maximum is 2.68/K, so the bound is essentially tight, and it is informative for all K ≥ 2.

The proof rests on an exact identity proved by `ring`: ‖R(x)−R(u)‖_F = 2√2·sin φ, where φ is the angle between the quaternions. The arcsin form you mentioned is also proved, as a corollary.

**3. The benchmarks had a competing-process confound and only thin statistics.**

- **Clean rerun.** The benchmarks were rerun with no concurrent builds or benchmarks (load average 2.6–2.7, from desktop processes), using 10 processes instead of 5.
- **Confidence intervals.** Every row now has a 95% bootstrap confidence interval (Tables 1–2).
- **Paired comparisons.** New Table 3 reports per-process ratios with confidence intervals. Two v1.0 claims are now withdrawn: the int32 array apply is not significantly faster than a float matrix at 2^20 vectors, and float array apply ties the float matrix. The composition speedups are confirmed, at 4.75–4.89× against a quaternion product and 7.6–7.8× against a matrix product.

**4. Two derivations were left implicit.**

Theorem 8 now has a short derivation of the normalization: removing the gcd scalar, multiplicativity of M and N, and N(q₀) = ∏pᵢ. Proposition 3 now derives item 4 from items 1 and 2.

**5. The link between the C code and Lean was informal.**

New subsection "Cross-checking the C library against Lean" (Section 6). It covers 108 test cases, including inputs on both sides of every documented int64 overflow limit:

- The C `__int128` path matches Lean `#eval` output byte for byte in all 108 cases.
- The checked int64 path matches in all 89 cases that fit, and reports overflow in all 19 that don't.
- The C tests now assert the machine-checked 2√2/K bound.

We state explicitly that this is evidence of agreement, not proof.

**Archive:** GitHub release v1.1 at https://github.com/abduallahmohamed/math/releases/tag/v1.1. Zenodo: all versions https://doi.org/10.5281/zenodo.24818839; v1.1 https://doi.org/10.5281/zenodo.24821005.
