import Ring.FreeGraphInput
import Ring.FreeLowerLaw
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {a b : ℝ} {ba : 1 < a-1} {bb : 1 < b-1}
    {U : XY → XY} {p : XY} {q r : FreeArgs bb}

theorem FreeTrace.unique (hq : FreeTrace bb U p q) (hr : FreeTrace bb U p r) : q = r := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply vectorValue_ext
    intro x hx
    exact add_left_cancel ((hq.1 x hx).trans (hr.1 x hx).symm)
  · apply weight_ext
    exact funext fun x => (hq.2.1 x).trans (hr.2.1 x).symm
  apply vectorValue_ext
  exact fun x hx => (hq.2.2 x hx).trans (hr.2.2 x hx).symm

theorem FreeTrace.lower {w : FreeArgs ba} (hw : FreeTrace ba U p w) (bb : 1 < b-1)
    (h : b ≤ a) : FreeTrace bb U p (freeLower ba bb h w) := by
  have ha : 1 < a := by linarith
  have hb : 1 < b := by linarith
  refine ⟨fun x hx => ?_,fun x => ?_,fun x hx => ?_⟩
  · exact (congrArg (x + ·) (lowerVector_value ha hb h (diskArgs ba w.1).1 hx)).trans (hw.1 x hx)
  · exact (congrFun (lower_weight_value ba bb (by linarith) (diskArgs ba w.1).2) x).trans (hw.2.1 x)
  exact (lowerVector_value ha hb h w.2 hx).trans (hw.2.2 x hx)

end Dust.Spectral.Spatial
