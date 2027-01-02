import Ring.TubeAverageChart
import Ring.TraceEnergy
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

structure AvgCut where
  val : XY × ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
  supp : tsupport val ⊆ avgRegion

def fiberAvg (ε : ℝ) (Y : XY → XY) (χ : AvgCut) (f : Space → ℝ) (z : XY) :=
  ∫ t : ℝ, χ.val (z,t) * f (avgPoint ε Y (z,t))

end Dust.Spectral.Spatial
