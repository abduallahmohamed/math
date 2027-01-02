import Ring.SmoothCoord
import Ring.RadiusMask

noncomputable section
open Metric Dust.Finite
open scoped ContDiff
namespace Dust.Spectral

theorem cut_coord {s : ℝ} (hs : 1 < s) (v : XY) :
    ∃ a : Coeff, ∀ p, sobolevEmbed hs a p = (fderiv ℝ diskCutoff (xy p) v : ℂ) := by
  apply smooth_coord hs (f := fun p => (fderiv ℝ diskCutoff (xy p) v : ℂ))
  · have hd : ContDiff ℝ ∞ (fderiv ℝ diskCutoff) :=
      diskCutoff_smooth.fderiv_right (by simp)
    exact Complex.ofRealCLM.contDiff.comp
      ((hd.comp xy.contDiff).clm_apply (contDiff_const (c := v)))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 3)
    intro p hp
    rw [mem_closedBall,dist_zero_right]
    by_contra! hn
    have h : 9 ≤ (xy p).1^2 + (xy p).2^2 := by rw [xy_norm_sq]; nlinarith
    apply hp
    simp [diskCutoff_deriv_zero (Or.inr h)]

end Dust.Spectral
#print axioms Dust.Spectral.cut_coord
