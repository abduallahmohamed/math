import Ring.MirrorTube
import Ring.MirrorMotionLaw
import Ring.FullAcceleration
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

def stateMotion (k : 1 < s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (y : ℝ × StateAt k) : XY → XY :=
  regularMotion y.1 ε y.2.2 (stateChart k Y z y) (poissonMetric (B y))

theorem SolvedTube.motion_mirror
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hm : ChartMirror Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2)) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ p ∈ closedRegion 2,
      let F := stateMotion k ε Y z (fun q => branchMetric hs 8 (v q) (φ q)) y
      F (verticalFlip p) = verticalFlip (F p) := by
  filter_upwards [h.state_mirror he hy hm hp ha hn] with y hu
  intro p hmem
  have hc : ContDiff ℝ 1 (deform (stateChart k Y z y)) := turn_c1 ha hy _ _ y
  have hd : ContDiff ℝ 1 (stateChart k Y z y) := by
    simpa only [deform,id_eq,add_sub_cancel_left] using hc.sub contDiff_id
  apply mirror_motion (stateChart_flip hm z y) hd hu
  rw [state_accel_value ha hy heq y (verticalFlip p) (mirror_mem hmem),
    state_accel_value ha hy heq y p hmem]
  have hv : Reflection k y.2.1.val.2 := y.2.1.property.2.1
  rw [hv.global]
  simp [verticalFlip]
  ring

end Dust.Spectral.Spatial
