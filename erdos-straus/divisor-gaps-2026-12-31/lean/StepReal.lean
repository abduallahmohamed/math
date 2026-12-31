import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Stepanov

/-- The choice D ≥ p^(1/4) turns the multiplicity estimate into a
power saving over the trivial count of p residue classes. -/
theorem real_bound {p B D N : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ D)
    (he : D+1=2*B) (hl : p≤D^4) (hc : N*D ≤ p*B+8*p+14*D) :
    (N:ℝ) ≤ (p:ℝ) / 2 + 200 * (p : ℝ) ^ ((3:ℝ)/4) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hp0 : (0:ℝ) < p := zero_lt_one.trans_le hp'
  have hd0 : (0:ℝ) < D := zero_lt_one.trans_le hd'
  have he' : (D:ℝ)+1=2*B := by exact_mod_cast he
  have hc' : (N:ℝ)*D ≤ (p:ℝ)*B+8*p+14*D := by exact_mod_cast hc
  have hl' : (p:ℝ) ≤ (D:ℝ)^4 := by exact_mod_cast hl
  have root : (p:ℝ)^((1:ℝ)/4) ≤ D := by
    have h := Real.rpow_le_rpow hp0.le hl' (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul hd0.le,show (↑(4:ℕ):ℝ)*(1/4) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have one := Real.one_le_rpow hp' (by norm_num : (0:ℝ) ≤ 3/4)
  have bound := mul_le_mul_of_nonneg_right root (zero_le_one.trans one)
  rw [← Real.rpow_add hp0,show (1:ℝ)/4 + 3/4 = 1 by norm_num, Real.rpow_one] at bound
  apply le_of_mul_le_mul_right _ hd0
  linarith only [hc', congrArg ((p:ℝ) * ·) he', bound,
    mul_le_mul_of_nonneg_left one hd0.le, hd0]

#print axioms real_bound
end Stepanov
