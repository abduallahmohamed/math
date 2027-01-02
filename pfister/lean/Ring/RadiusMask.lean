import Ring.DriftBound
import Ring.Coordinates

noncomputable section
open Real Metric Dust.Force Dust.Finite
open scoped ContDiff
namespace Dust.Spectral

/-- A smooth plateau containing the active drift region. -/
def mask (p : Plane) := smoothTransition (10 - ‖p‖^2)

theorem mask_one {p : Plane} (h : taper (xy p) ≠ 0) : mask p = 1 := by
  have hs : (xy p).1^2+(xy p).2^2 ≤ 3^2 := by
    by_contra hn
    exact h (taper_outside hn)
  rw [xy_norm_sq] at hs
  exact smoothTransition.one_of_one_le (by linarith)

theorem mask_smooth : ContDiff ℝ ∞ mask := by
  unfold mask
  exact smoothTransition.contDiff.comp (f := fun p : Plane => 10 - ‖p‖^2)
    (by simp only [← xy_norm_sq,xy_apply]; fun_prop)

theorem mask_compact : HasCompactSupport mask := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 4)
  intro p hp
  rw [mem_closedBall,dist_zero_right]
  by_contra! hn
  exact hp (smoothTransition.zero_of_nonpos (by nlinarith))

theorem taper_compact : HasCompactSupport (fun p : Plane => taper (xy p)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 3)
  intro p hp
  rw [mem_closedBall,dist_zero_right]
  by_contra! hn
  apply hp
  change taper (xy p) = 0
  unfold taper
  rw [xy_norm_sq]
  exact smoothTransition.zero_of_nonpos (by nlinarith)

end Dust.Spectral
#print axioms Dust.Spectral.mask_one
#print axioms Dust.Spectral.mask_smooth
#print axioms Dust.Spectral.mask_compact
#print axioms Dust.Spectral.taper_compact
