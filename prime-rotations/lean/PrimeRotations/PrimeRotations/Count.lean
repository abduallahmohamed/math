import Mathlib
import PrimeRotations.Quat

set_option linter.style.header false

/-!
# Part C — counting integer quaternions of prime norm, and a factorisation example

The number of integer (Lipschitz) quaternions of norm `p` is `8 (p + 1)` for an odd prime `p`
(Jacobi's four-square theorem).  This file verifies it by kernel computation for
`p = 3, 5, 7, 13`; the general statement is `card_quatsOfNorm_prime` in `Count3.lean`.
-/

namespace PrimeRotations

/-- All integer quaternions `(a, b, c, d)` of norm `n`, found by searching the box
`[-√n, √n]⁴` (`quats_of_norm` in the Python file). -/
def quatsOfNorm (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let I : Finset ℤ := Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n)
  (I ×ˢ I ×ˢ I ×ˢ I).filter fun q => normT q = n

private theorem mem_Icc_of_sq_le {n : ℕ} {x : ℤ} (h : x ^ 2 ≤ n) :
    x ∈ Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n) := by
  have h1 : x.natAbs ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt']
    have : ((x.natAbs ^ 2 : ℕ) : ℤ) ≤ n := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]; exact h
    exact_mod_cast this
  rw [Finset.mem_Icc, ← abs_le]
  have : (x.natAbs : ℤ) ≤ Nat.sqrt n := by exact_mod_cast h1
  rwa [Int.natCast_natAbs] at this

/-- The search box is complete: `quatsOfNorm n` is exactly the set of integer quaternions
of norm `n`. -/
theorem mem_quatsOfNorm (n : ℕ) (q : ℤ × ℤ × ℤ × ℤ) : q ∈ quatsOfNorm n ↔ normT q = n := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [quatsOfNorm, Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  intro h
  simp only [normT, qnorm] at h
  refine ⟨mem_Icc_of_sq_le ?_, mem_Icc_of_sq_le ?_, mem_Icc_of_sq_le ?_, mem_Icc_of_sq_le ?_⟩ <;>
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- 24 integer quaternions of norm 2 … -/
theorem card_quatsOfNorm_two : (quatsOfNorm 2).card = 24 := by decide +kernel
/-- `8 (p + 1)` integer quaternions of norm `p`, for `p = 3`. -/
theorem card_quatsOfNorm_three : (quatsOfNorm 3).card = 8 * (3 + 1) := by decide +kernel
theorem card_quatsOfNorm_five : (quatsOfNorm 5).card = 8 * (5 + 1) := by decide +kernel
theorem card_quatsOfNorm_seven : (quatsOfNorm 7).card = 8 * (7 + 1) := by decide +kernel
theorem card_quatsOfNorm_thirteen : (quatsOfNorm 13).card = 8 * (13 + 1) := by decide +kernel

/-! ### Peeling a prime factor (soundness direction and a worked example)

Here: whenever `q = π * r`, left-multiplying by `conj π` gives exactly `N(π) • r`, so dividing by
`N(π)` recovers the cofactor.  The existence half of the peeling step (for every odd prime
`p ∣ N q` with `q ≢ 0 (mod p)` there is `π` of norm `p` with `conj π * q ≡ 0 (mod p)`) is proved
in `Factor.lean` (`exists_prime_norm_conj_mul`, `exists_prime_left_factor`). -/

/-- If `q = π * r` then `conj π * q = N(π) • r` (explicit-product form). -/
theorem conj_qmul_qmul (π r : ℤ × ℤ × ℤ × ℤ) :
    qmul (π.1, -π.2.1, -π.2.2.1, -π.2.2.2) (qmul π r) =
      (normT π * r.1, normT π * r.2.1, normT π * r.2.2.1, normT π * r.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := π
  obtain ⟨e, f, g, h⟩ := r
  simp only [qmul, normT, qnorm, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The same for Mathlib quaternions: `conj π * (π * r)` has components `N(π) * r`. -/
theorem star_mul_mul (π r : Quaternion ℤ) :
    (star π * (π * r)).re = Quaternion.normSq π * r.re ∧
    (star π * (π * r)).imI = Quaternion.normSq π * r.imI ∧
    (star π * (π * r)).imJ = Quaternion.normSq π * r.imJ ∧
    (star π * (π * r)).imK = Quaternion.normSq π * r.imK := by
  simp only [Quaternion.normSq_def']
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- Worked example: `q = (2 + k)(1 + i + j) = 2 + i + 3j + k` has norm `15 = 5 · 3`;
peeling `π = 2 + k` (norm 5) gives `conj π * q = 5 • (1 + i + j)`. -/
theorem peel_example :
    qmul (2, 0, 0, 1) (1, 1, 1, 0) = (2, 1, 3, 1) ∧ normT (2, 1, 3, 1) = 15 ∧
      qmul (2, 0, 0, -1) (2, 1, 3, 1) = (5 * 1, 5 * 1, 5 * 1, 5 * 0) := by decide

end PrimeRotations
