import Ring.NewtonAsymptotic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory
namespace Dust.Spectral

/-- Integrate the directional derivative along an outgoing ray. -/
theorem ray_test {φ : Space → ℝ} (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (y v : Space) (hv : v ≠ 0) :
    (∫ r in Set.Ioi (0:ℝ), fderiv ℝ φ (y + r • v) v) = -φ y := by
  let ray : ℝ → Space := fun r => y + r • v
  have hs : HasCompactSupport (φ ∘ ray) := by
    obtain ⟨C,hC⟩ := hc.isCompact.isBounded.exists_norm_le
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:ℝ) ((C + ‖y‖) / ‖v‖))
    intro r hr
    have hb := hC (ray r) (subset_tsupport φ hr)
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (norm_pos_iff.mpr hv),← norm_smul]
    have he : r • v = ray r - y := (add_sub_cancel_left y _).symm
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add_left hb _)
  have h₁ : ContDiff ℝ 1 (φ ∘ ray) := hd.comp (by unfold ray; fun_prop)
  have h₂ (r : ℝ) : deriv (φ ∘ ray) r = fderiv ℝ φ (y + r • v) v := by
    have hr : HasDerivAt ray v r := by
      simpa only [one_smul] using (((hasDerivAt_id' r).smul_const v).const_add y)
    exact ((hd.differentiable one_ne_zero (ray r)).hasFDerivAt.comp_hasDerivAt r hr).deriv
  simp_rw [← h₂]
  simpa [ray] using hs.integral_Ioi_deriv_eq h₁ 0

end Dust.Spectral
