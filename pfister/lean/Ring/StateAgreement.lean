import Ring.StateProjection
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option synthInstance.maxSize 4096
variable {t : ℝ}

def StateAgreement (h : 1 < s) (k : 1 < t) (l : t ≤ s)
    (hs : 3/2 < s-1) (ht : 3/2 < t-1) (ε : ℝ) (Y : XY → XY) (z : StateAt h) : Prop :=
  ∀ u φ v ψ,
    SolvedTube hs 8 ε ((0:ℝ),z) (stateChart h Y z) Prod.fst (fun y => y.2.2) u φ →
    SolvedTube ht 8 ε ((0:ℝ),lowerState h k l z) (stateChart k Y (lowerState h k l z))
      Prod.fst (fun y => y.2.2) v ψ →
    ∀ᶠ y in 𝓝 ((0:ℝ),z), branchMetric hs 8 (u y) (φ y) =
      branchMetric ht 8 (v (stateProjection h k l y)) (ψ (stateProjection h k l y))

end Dust.Spectral.Spatial
