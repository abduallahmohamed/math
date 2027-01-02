import Ring.LimitMass

open Dust.Finite Dust.Clock Set
namespace Dust.Spectral

/-- The same compact box works for all allowed thicknesses and baseline charts. -/
theorem limit_support_box {ε : ℝ} {W : XY → XY} (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : BaselineChart W) : Function.support (limitDensity ε W) ⊆ fixedBox := by
  have hu (p : XY) (hp : 3 < rad p) : undo W p = p := by
    have hf : deform W p = p := by simp [deform,hw.outside p hp]
    simpa only [hf] using hw.small.left p
  intro x hx
  by_contra ho
  have hr : 1 ≤ rad (sectionAt ε x) :=
    le_of_not_gt fun h => ho (section_box he (by linarith))
  have hz : density (sectionAt ε x) = 0 := normalizedWeight_spec.1.vacuum _ hr
  apply hx
  simp [limitDensity,spatialDensity,revolve_outside he hu ho,limitLabel,hz]

theorem limit_compact {ε : ℝ} {W : XY → XY} (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : BaselineChart W) : HasCompactSupport (limitDensity ε W) := by
  exact HasCompactSupport.of_support_subset_isCompact fixedBox_compact (limit_support_box he hw)

end Dust.Spectral
