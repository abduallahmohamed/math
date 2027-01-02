import Ring.TraceStep
import Ring.TraceLift
import Ring.TubeField
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite

theorem cylinder_trace_integer (hs : 3/2 < s-1) (hn : ∃ n : ℕ, s = n) :
    CylinderTrace hs := by
  apply trace_lift hs
  obtain ⟨n,rfl⟩ := hn
  cases n with
  | zero => norm_num at hs
  | succ n =>
    push_cast
    rw [add_sub_cancel_right]
    exact trace_bound n

theorem meridian_trace_integer {hs : 3/2 < s-1} {ε : ℝ} {Y : XY → XY}
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) :
    MeridianTrace hs ε Y :=
  cylinder_trace_suffices he hy (cylinder_trace_integer hs hn)

end Dust.Spectral.Spatial
