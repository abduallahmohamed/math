import Ring.ShellMean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Real
namespace Dust.Clock

def firstShell (r s : ℝ) (k : ℤ) : ℂ :=
  ∫ θ in (-π)..π, circleMap 0 1 θ ^ k / ((r:ℂ) - s * circleMap 0 1 θ)

lemma shell_den_ne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) (θ : ℝ) :
    (r : ℂ) - s * circleMap 0 1 θ ≠ 0 := by
  apply sub_ne_zero.mpr
  apply ne_of_apply_ne norm
  simpa [norm_mul,abs_of_pos hr,abs_of_pos hs] using hne

lemma first_cont (k : ℤ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    Continuous (fun θ => circleMap 0 1 θ ^ k / ((r:ℂ) - s * circleMap 0 1 θ)) := by
  have hc : Continuous (circleMap 0 1) := by fun_prop
  exact (hc.zpow₀ k (fun _ => Or.inl (circleMap_ne_center one_ne_zero))).div
    (continuous_const.sub (continuous_const.mul hc)) (shell_den_ne hr hs hne)

lemma unit_zpow_mean {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (-π)..π, circleMap 0 1 θ ^ k) = 0 := by
  have he (θ : ℝ) : circleMap 0 1 θ ^ k = Complex.exp (k * Complex.I * θ) := by
    rw [circleMap_zero, Complex.ofReal_one,one_mul,← Complex.exp_intCast_mul]
    ring_nf
  simp_rw [he]
  rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero),
    ← he,← he]
  simp [circleMap_zero,Complex.exp_neg]

lemma first_rec (k : ℤ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    (r:ℂ)*firstShell r s k - s*firstShell r s (k+1) =
    ∫ θ in (-π)..π, circleMap 0 1 θ ^ k := by
  unfold firstShell
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub]
  case hf => exact (continuous_const.mul (first_cont k hr hs hne)).intervalIntegrable _ _
  case hg => exact (continuous_const.mul (first_cont (k+1) hr hs hne)).intervalIntegrable _ _
  apply intervalIntegral.integral_congr
  intro θ _
  have hθ := shell_den_ne hr hs hne θ
  dsimp only
  rw [zpow_add₀ (circleMap_ne_center one_ne_zero), zpow_one]
  field_simp

lemma first_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    firstShell r s 0 = if s < r then ((2*π:ℝ):ℂ) / r else 0 := by
  have hn : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr]
  have ht := shell_mean (r:ℂ) hs (by rw [hn]; exact hne)
  rw [hn] at ht
  simpa [firstShell,circleMap_zero,div_eq_mul_inv] using ht

theorem first_low (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    firstShell r s (-(n:ℤ)) = if s < r then ((2*π:ℝ):ℂ) * ((s:ℂ)/r)^n / r else 0 := by
  induction n with
  | zero => simp [first_zero hr hs hne]
  | succ n ih =>
    have he := first_rec (-(↑(n+1:ℕ):ℤ)) hr hs hne
    rw [unit_zpow_mean (by omega),show -(↑(n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega,ih] at he
    apply mul_left_cancel₀ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne')
    rw [sub_eq_zero.mp he]
    split_ifs
    · have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [pow_succ]
      field_simp
    · ring

theorem first_high (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    firstShell r s ((n:ℤ)+1) = if s < r then 0 else -((2*π:ℝ):ℂ) * ((r:ℂ)/s)^n / s := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  induction n with
  | zero =>
    have he := first_rec 0 hr hs hne
    rw [first_zero hr hs hne] at he
    simp only [zpow_zero,intervalIntegral.integral_const,Complex.real_smul,mul_one,
      sub_neg_eq_add,← two_mul] at he
    rw [Nat.cast_zero]
    apply mul_left_cancel₀ hs'
    rw [show (s:ℂ)*firstShell r s (0+1) = (r:ℂ)*(if s<r then ((2*π:ℝ):ℂ)/r else 0) -
      ((2*π:ℝ):ℂ) by linear_combination -he]
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    split_ifs <;> field_simp <;> ring
  | succ n ih =>
    have he := first_rec ((n:ℤ)+1) hr hs hne
    rw [unit_zpow_mean (by omega),ih] at he
    apply mul_left_cancel₀ hs'
    rw [Nat.cast_succ,← sub_eq_zero.mp he]
    split_ifs
    · ring
    · rw [pow_succ]
      field_simp
end Dust.Clock
