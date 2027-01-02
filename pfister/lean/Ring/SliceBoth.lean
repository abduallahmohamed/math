import Ring.SliceData
import Ring.FreeTracePath
import Ring.FreeEstimates
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {s a b ε : ℝ} {bs : 1 < s-1} {ba : 1 < a-1} {bb : 1 < b-1}
    {k : 1 < s} {i : 1 < a} {j : 1 < b} {U G Y : XY → XY}

theorem projected_trace (ba : 1 < a-1) (ha : 3 < a) (h : a ≤ s)
    {y : ℝ × StateAt k} (hu : ExtendedMotion k (vectorValue k (positionPart k y.2)) U) :
    FreeTrace ba U 0 (graphInput ba (stateProjection k (show 1 < a by linarith) h y).2.1) := by
  rw [stateProjection_apply]
  apply graphInput_trace ba (by linarith)
  · exact contDiff_id.add (hu.2.1.of_le (by norm_num))
  intro x hx
  exact (hu.1 hx).trans (lowerVector_value k (by linarith : 1 < a) h _ hx).symm

theorem slice_both (l : b ≤ a) (m : a ≤ s) (hs : 6 ≤ s) (ha : 3 < a) (ha' : a ≤ 5)
    (hb : 3 < b) {y : ℝ × StateAt k} {N : StateMap i} {P : StateMap j}
    {f : FreeArgs bb → DiskVector j} {g : FreeArgs ba → DiskVector i} {r : FreeArgs bs → DiskVector k}
    (hu : ExtendedMotion k (vectorValue k (positionPart k y.2)) U)
    (hf : SliceData bb P (stateProjection k j (l.trans m) y) f)
    (hg : SliceData ba N (stateProjection k i m y) g)
    (hr : ContDiffAt ℝ ∞ r (graphInput bs y.2.1))
    (hfg : ∀ᶠ q in 𝓝 (graphInput ba (stateProjection k i m y).2.1),
      f (freeLower ba bb l q) = lowerVector i j l (g q))
    (hgr : ∀ᶠ q in 𝓝 (graphInput bs y.2.1), g (freeLower bs ba m q) = lowerVector k i m (r q))
    (hv : ReadsKick ba g U G) :
    FreeForce ba bb l (stateOutput j P (stateProjection k j (l.trans m) y)) U G ∧
    FreeForce bs ba m (stateOutput i N (stateProjection k i m y)) U G := by
  have hx := projected_trace ba ha m (y := y) hu
  have hz := projected_trace bb hb (l.trans m) (y := y) hu
  have hw := graphInput_trace bs (by linarith) y.2.1
    (contDiff_id.add (hu.2.1.of_le (by norm_num))) hu.1
  refine ⟨hf.force l hz hx hg.1 hfg ?_,hg.force m hx hw hr hgr hv⟩
  obtain ⟨T,ht,_,hT⟩ := free_trace_path ba hs ha ha' m (y := y) hu
  apply hv.lower l ht hT
  rw [hT.self_of_nhds.unique hx]
  exact hfg

end Dust.Spectral.Spatial
