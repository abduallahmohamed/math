import Ring.FieldAt
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {t : ℝ}

def stateProjection (h : 1 < s) (k : 1 < t) (l : t ≤ s) :
    ℝ × StateAt h →L[ℝ] ℝ × StateAt k :=
  let A := lowerVector h k l
  let G := ((A.prodMap A).comp (motionGraph h).subtypeL).codRestrict
    (motionGraph k) (fun z => lowerGraph_mem h k l z)
  (ContinuousLinearMap.id ℝ ℝ).prodMap (G.prodMap (ContinuousLinearMap.id ℝ ℝ))

theorem stateProjection_apply (h : 1 < s) (k : 1 < t) (l : t ≤ s) (q : ℝ × StateAt h) :
    stateProjection h k l q = (q.1, lowerState h k l q.2) := rfl

theorem stateChart_agree {h : 1 < s} (k : 1 < t) (l : t ≤ s)
    {z : StateAt h} (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2))
    (q : ℝ × StateAt h) :
    EqOn (stateChart h Y z q)
      (stateChart k Y (lowerState h k l z) (stateProjection h k l q)) (closedRegion 2) := by
  have hb : EqOn Y (vectorValue k (positionPart k (lowerState h k l z))) (closedRegion 2) := by
    intro p hp
    rw [lower_position,lowerVector_value _ _ _ _ hp,ha hp]
  have hg := turn_agree (V := fun p : ℝ × StateAt h => positionPart h p.2)
    (x := ((0:ℝ),z)) ha q
  have hh := turn_agree (V := fun p : ℝ × StateAt k => positionPart k p.2)
    (x := ((0:ℝ),lowerState h k l z)) hb (stateProjection h k l q)
  refine hg.trans (EqOn.trans ?_ hh.symm)
  intro p hp
  rw [stateProjection_apply,lower_position,lowerVector_value _ _ _ _ hp]

end Dust.Spectral.Spatial
