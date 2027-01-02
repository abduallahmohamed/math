import Ring.FieldEstimates
import Ring.ForceCommutator
import Ring.OrbitKick
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

theorem force_root {B : ℝ × StateAt k → Metric} {y : ℝ × StateAt k} {U : XY → XY}
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (hr : RepresentsMotion k ε Y z B y 0)
    (hu : ExtendedMotion k (vectorValue k (positionPart k y.2)) U) :
    ∀ x, rad x < 2 → speedSq x • (arcSecond U x - x) +
      kickForce y.1 ε y.2.2 (stateChart k Y z y) (poissonMetric (B y)) 0 x = 0 := by
  intro x hx
  have hw : EqOn (stateChart k Y z y) (vectorValue k (positionPart k y.2)) (closedRegion 2) :=
    turn_agree (V:=fun q : ℝ × StateAt k => positionPart k q.2) (x:=((0:ℝ),z)) heq y
  have ha : U =ᶠ[𝓝 x] stateChart k Y z y := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hx)] with q hq
    have h : q ∈ closedRegion 2 := (Real.sqrt_le_iff.mp hq.le).2
    exact (hu.1 h).trans (hw h).symm
  have hz := (hr.1 (show x ∈ closedRegion 2 from (Real.sqrt_le_iff.mp hx.le).2)).symm
  rw [arc_second_eq ha,arcSecond,add_sub_cancel_right]
  simp only [kickForce,add_zero]
  apply hz.trans
  simp [vectorValue,diskValue]

end Dust.Spectral.Spatial
