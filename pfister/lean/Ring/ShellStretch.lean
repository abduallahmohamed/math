import Ring.ShellDilation

noncomputable section
open MeasureTheory
namespace Dust.Spectral.Spatial

private lemma stretch_square {f : Domain → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp _‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq,hx]

private lemma stretch_weight {s : ℝ} (hs : 0 ≤ s) {R : ℝ} (hR : 1 ≤ R) (x : Domain) :
    weight s x ≤ weight s (R • x) := by
  have hr : 0 ≤ R := by linarith
  unfold weight
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [norm_smul,Real.norm_of_nonneg hr]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) hR) 2) _

/-- Spatial dilation contributes R³ to the squared norm, bounded by R⁴ for R ≥ 1. -/
theorem shell_stretch {s : ℝ} (hs : 0 ≤ s) {R : ℝ} (hR : 1 ≤ R) {a : Domain → ℂ}
    (ha : MemLp (fun p => weight s p • a p) 2 volume)
    (hb : MemLp (fun p : Domain => weight s p • ((R^3 : ℝ) • a (R • p))) 2 volume) :
    ‖hb.toLp _‖ ≤ R^2 * ‖ha.toLp _‖ := by
  have hr : 0 < R := by linarith
  let f := fun x => ‖weight s x • a x‖ ^ 2
  have hf : Integrable f := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hi := (integrable_comp_smul_iff volume f hr.ne').mpr hf
  have hd : Module.finrank ℝ Domain = 3 := by simp [Domain]
  apply le_of_sq_le_sq _ (by positivity)
  rw [stretch_square,mul_pow,stretch_square]
  calc
    _ ≤ ∫ x : Domain, (R^3)^2 * f (R • x) := by
      apply integral_mono ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb)
        (hi.const_mul _)
      intro x
      dsimp only [f]
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simp only [norm_smul,Real.norm_of_nonneg (weight_pos s _).le,
        Real.norm_of_nonneg (by positivity : 0 ≤ R^3)]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (stretch_weight hs hR x) (norm_nonneg _)) (by positivity)
    _ = R^3 * ∫ x, f x := by
      rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume f R (hR := hr.le),
        hd,smul_eq_mul]
      field_simp
    _ ≤ (R^2)^2 * ∫ x, f x := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by decide))
        (integral_nonneg fun x => sq_nonneg _)

end Dust.Spectral.Spatial
