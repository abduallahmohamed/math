import Ring.RegularFamily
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

theorem SolvedTube.state_family
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2)) :
    MotionFamily k ε Y z (fun q => branchMetric hs 8 (v q) (φ q)) := by
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt k => y.2.2) (0,z) := contDiffAt_snd.snd
  have hv : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt k => positionPart k y.2) (0,z) :=
    (positionPart k).contDiff.contDiffAt.comp _ contDiffAt_snd
  exact h.regular_family hn he contDiffAt_fst rfl ((hl.div_const ε).sqrt (div_pos hp he.1).ne')
    (turn_components hv heq).1 (state_velocity ha hy heq) (state_acceleration ha hy heq)

theorem SolvedTube.residual
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hm : ChartMirror Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2)) :
    ∃ M : ℝ × StateAt k → mirrorDisk k × ℝ, ContDiffAt ℝ ∞ M (0,z) ∧
      ∀ᶠ y in 𝓝 ((0:ℝ),z), RepresentsMotion k ε Y z
        (fun q => branchMetric hs 8 (v q) (φ q)) y (M y) :=
  h.motion_family he hy hm hp ha hn heq (h.state_family he hy hp ha hn heq)

end Dust.Spectral.Spatial
