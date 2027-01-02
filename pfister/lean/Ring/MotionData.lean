import Ring.MotionFamily
import Ring.StateMatch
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

def MotionData (k : 1 < s) (ε : ℝ) (z : StateAt k)
    (N : StateAt k → mirrorDisk k × ℝ) (Y : XY → XY)
    (B : ℝ × StateAt k → Metric) : Prop :=
  MotionFamily k ε Y z B ∧
    (∀ᶠ w in 𝓝 z, RepresentsMotion k ε Y z B (0,w) (N w)) ∧
    ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.1 → RepresentsMotion k ε Y z B y 0 →
      SmoothState k y.2 ∧ ∀ i j, ContDiff ℝ ∞ (fun x => poissonMetric (B y) x i j)

end Dust.Spectral.Spatial
