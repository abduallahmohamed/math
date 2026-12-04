# PrimeRotations

Lean 4 + Mathlib formalisation of an exact 3D rotation framework: the 24 cube rotations as
signed permutations, and rational rotations `(1/N) • M(q)` from integer quaternions `q`, with
existence, uniqueness and counting of factorisations into prime-norm quaternions.

No `sorry`, no extra axioms, no `native_decide` (a few finite checks use `decide +kernel`).
Toolchain: see `lean-toolchain` (Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2`).

## Files (`PrimeRotations/`)

| File | Contents | Main theorems |
|---|---|---|
| `Cube.lean` | Signed permutations, the cube group | `card_cubeGroup` (24), `SignedPerm.toMatrix_orthogonal`, `SignedPerm.toMatrix_mul`, `SignedPerm.apply_eq_mulVec`, `RX_toMatrix`, `RX_mul_RY_ne`, `RX_pow_four` |
| `CubeSymmetry.lean` | The cube group is the rotation group of the cube | `int_SO3_iff_cubeGroup` (SO(3,ℤ) = cubeGroup), `preserves_vertices_iff`, `cubeSymmetryGroup`, `cubeEquiv`, `natCard_cubeSymmetryGroup` (24) |
| `Quat.lean` | `rotInt`, `rotQ`, `rotRat`, norm | `rotInt_transpose_mul`, `det_rotInt`, `rotQ_mul`, `normSq_mul`, `rotRat_mem_specialOrthogonalGroup`, `rotInt_two_add_k`, `RX_eq_rotRat` |
| `Count.lean` | `quatsOfNorm`, kernel-checked counts | `mem_quatsOfNorm`, `card_quatsOfNorm_three/five/seven/thirteen`, `conj_qmul_qmul` |
| `Factor.lean` | Peeling lemma and factorisation | `exists_prime_norm_conj_mul`, `exists_prime_left_factor`, `exists_left_factor_two`, `exists_factorization`, `exists_rotation_factorization`, `rotQ_of_normSq_eq_one` |
| `Unique.lean` | Uniqueness up to unit migration | `left_prime_factor_unique`, `factorization_unique`, `rotation_factorization_unique` |
| `Surj.lean` | Surjectivity onto SO(3, ℚ) | `exists_int_quat_of_SO3`, `SO3_eq_prod_prime_rotations` |
| `Approx.lean` | Rounding error bound over ℝ | `round_rotation_error` (max-entry error ≤ 36 / K, K ≥ 2) |
| `ApproxTight.lean` | Tight Frobenius rounding bound | `frob_identity`, `round_rotation_frobSq` (≤ 8/K²), `round_rotation_frobenius` / `round_rotation_frobenius_norm` (≤ 2√2/K, K > 1), `round_rotation_arcsin`, `round_rotation_entry` |
| `Count2.lean` | Backtracking | `red_mul_eq_zero_iff`, `backtrack_orbit` |
| `Count3.lean` | General counts | `ncard_normSet_prime` / `card_quatsOfNorm_prime` (8(p+1)), `primSet_step`, `card_primQuatsOfNorm_prime_pow`, `ncard_primitive_prime_pow` (8(p+1)p^(k-1)), `ncard_normSq_eq_zero` |
| `RotLevel.lean` | Rotation-level statements | `eq_or_eq_neg_of_rotQ_eq`, `eq_or_eq_neg_of_rotRat_eq`, `factorization_unique_of_rotRat_eq`, `rotation_factorization_unique_of_rotRat_eq`, `ncard_rotQ_image_primSet` / `ncard_rotRat_image_primSet` (4(p+1)p^(k-1)), `closure_RX_RY_RZ`, `card_rot_norm_two` |

`Axioms.lean` (project root) prints the axioms of the main theorems.

## Build and check

```
lake exe cache get        # fetch prebuilt Mathlib (do not build Mathlib from source)
lake build                # must end with "Build completed successfully"
lake env lean Axioms.lean # every line should list only propext, Classical.choice, Quot.sound
```
