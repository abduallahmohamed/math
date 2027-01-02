import Ring.TrialReflection
import Ring.SymmetricBaseline
import Ring.EinsteinSource
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

open Dust.RelMotion

def flipSpace (x : Space) : Space := ![x 0, -x 1, -x 2]
def FieldMirror (B : Metric) : Prop := ∀ x, B (flipSpace x) = reflectMetric (B x)
def ChartMirror (W : XY → XY) : Prop := ∀ p, W (verticalFlip p) = verticalFlip (W p)

theorem FieldMirror.apply {B : Metric} (h : FieldMirror B) (x : Space) (i j : Index) :
    B (flipSpace x) i j = futureSign i * futureSign j * B x i j := by rw [h]; rfl

theorem flipSpace_twice (x : Space) : flipSpace (flipSpace x) = x := by
  funext i
  fin_cases i <;> simp [flipSpace]

end Dust.Spectral.Spatial
