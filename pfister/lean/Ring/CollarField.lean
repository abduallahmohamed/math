import Ring.OffSource
import Ring.LabelAverage
import Ring.CollarPairs
noncomputable section
open Dust.Finite Dust.Clock Set MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
variable {u : XY → XY} {k : NNReal} {e : ℝ}
set_option maxHeartbeats 1000000

theorem vacuum_field_smooth (hc : LocalChart u k (closedRegion (3/2)))
    (he : e ∈ Ioc (0:ℝ) (1/24)) {x : XY} (hx : x ∈ closedRegion 2)
    (hr : 3/2 < rad x) (a b : ℝ) :
    ContDiffAt ℝ ∞ (signedField u (closedRegion (3/2)) density (radialPart e a b)) (deform u x) := by
  let K := ↥(closedRegion (3/2))
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_closedRegion _)
  have hy : Continuous (fun y : K => deform u y.val) :=
    hc.forward.continuous.comp continuous_subtypeVal
  let := density_finite
  let := neg_density_finite
  exact (off_source (labelMass _ (posWeight density)) hy _ (radial_smooth_pair a b he)
    _ (collar_pair hc hx hr)).sub (off_source (labelMass _ (posWeight (-density))) hy _
      (radial_smooth_pair a b he) _ (collar_pair hc hx hr))

def collarAccel (e t r : ℝ) (u : XY → XY) (p : XY) : XY :=
  (speedSq (r,0))⁻¹ • ((t / (1+e*p.1)^3,0) -
    (signedField u (closedRegion (3/2)) density (radialPart e 1 0) p,
     signedField u (closedRegion (3/2)) density (radialPart e 0 1) p))

theorem collarAccel_smooth (hc : LocalChart u k (closedRegion (3/2)))
    (he : e ∈ Ioc (0:ℝ) (1/24)) {x : XY} (hx : x ∈ closedRegion 2)
    (hr : 3/2 < rad x) (t r : ℝ) :
    ContDiffAt ℝ ∞ (collarAccel e t r u) (deform u x) := by
  have hn : 0 < 1 + e*(deform u x).1 := lt_of_lt_of_le (by norm_num) (chart_radius hc he hx)
  have hs : ContDiffAt ℝ ∞ (fun p : XY => (t / (1+e*p.1)^3,(0:ℝ))) (deform u x) := by
    fun_prop (disch := exact pow_ne_zero _ hn.ne')
  exact (contDiffAt_const (c := (speedSq (r,0))⁻¹)).smul (hs.sub ((vacuum_field_smooth hc he hx hr 1 0).prodMk
    (vacuum_field_smooth hc he hx hr 0 1)))

end Dust.Spectral
