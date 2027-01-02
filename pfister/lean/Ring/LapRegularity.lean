import Ring.StateLinear
import Ring.StateMatch
import Ring.LapInduction
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem lap_regularity {a b : ℝ} {k : 1 < s} {i : 1 < a} {j : 1 < b}
    {l : b ≤ a} {m : a ≤ s} (hs : 1 < s-2) (hb : 1 < b-2) (hr : s = b+2)
    {D : StateAt j →L[ℝ] (DiskOutput j × ℝ)}
    {E : StateAt i →L[ℝ] (DiskOutput i × ℝ)}
    (hg : InverseGain i j l D) (hg' : InverseGain k i m E)
    {w : StateAt k} {U : XY → XY}
    (he : ExtendedMotion k (vectorValue k (positionPart k w)) U)
    (hy : LapOutput i j l D U) (hy' : LapOutput k i m E U) :
    SmoothState k w := by
  have ho := lap_induction hs w.1 he hb hr hg hg' hy hy'
  exact ⟨U,(smooth_of_orders k ho).1,he.1⟩

end Dust.Spectral.Spatial
