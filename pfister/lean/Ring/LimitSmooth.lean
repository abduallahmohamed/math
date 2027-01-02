import Ring.LimitMass
import Ring.Candidate

open Dust.Finite Dust.Clock Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral

/-- The meridional denominator is positive near the entire closed disk.
Farther away the numerator vanishes identically. -/
theorem limit_smooth {ε : ℝ} {W : XY → XY} (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : BaselineChart W) : ContDiff ℝ ∞ (limitDensity ε W) := by
  have hv (a : XY) (ha : 1 ≤ rad a) : limitLabel ε W a = 0 := by
    have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ ha
    simp [limitLabel, hz]
  have hs : ContDiff ℝ ∞ (limitLabel ε W) := by
    rw [contDiff_iff_contDiffAt]
    intro a
    by_cases ha : 1 < rad a
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [rad_cont.continuousAt.eventually (lt_mem_nhds ha)] with p hp
      exact hv p hp.le
    have hr : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
    have hj : 0 < areaAt W a := hw.small.positive a
    have hd : ContDiff ℝ ∞ (fun p => 2 * radiusAt ε W p * ε^2 * areaAt W p) :=
      ((contDiff_const.mul (radiusAt_smooth hw ε)).mul contDiff_const).mul (areaAt_smooth hw)
    have := he.1
    exact Clock.density_smooth.contDiffAt.fun_div hd.contDiffAt (by positivity)
  have hu (p : XY) (hp : 3 < rad p) : undo W p = p := by
    have h : deform W p = p := by simp [deform, hw.outside p hp]
    simpa only [h] using hw.small.left p
  exact (section_smooth he hs hv).comp (revolve_smooth he hw.inverse hu)

end Dust.Spectral
