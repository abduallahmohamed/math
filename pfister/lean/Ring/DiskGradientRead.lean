import Ring.OrbitKick
import Ring.StateFamily
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

theorem disk_gradient_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {K : E → XY → XY} {k : 1 < s} (ha : 1 < s-2)
    (h1 : DiskFamily k x (fun q p => (K q p).1))
    (h2 : DiskFamily k x (fun q p => (K q p).2))
    (hd : ∀ y, ContDiff ℝ 1 (K y)) (c : CollarKey) :
    ContinuousAt (fun q : E × CollarKey => fderiv ℝ (K q.1) (arcLabel q.2)) (x,c) := by
  obtain ⟨A,ha₁,hA⟩ := h1
  obtain ⟨B,ha₂,hB⟩ := h2
  have h := arc_partial (vectorValue k) (arc_eval k ha)
  have hp : ContinuousAt (fun q : E × CollarKey => ((A q.1,B q.1),arcLabel q.2)) (x,c) :=
    ((ha₁.prodMk ha₂).continuousAt.comp (f := Prod.fst) (x := (x,c)) continuousAt_fst).prodMk
      (arc_label_cont.continuousAt.comp (x := (x,c)) continuousAt_snd)
  apply (h.continuousAt.comp (x := (x,c)) hp).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually hA,continuousAt_fst.eventually hB] with q hq hq'
  have he : EqOn (vectorValue k (A q.1,B q.1)) (K q.1) (closedRegion 2) :=
    fun p hm => Prod.ext (hq p hm) (hq' p hm)
  have hm := (arc_label_mem q.2).1
  exact (arc_uniqueDiff _ hm).eq ((hd q.1).differentiable one_ne_zero _).hasFDerivAt.hasFDerivWithinAt
    (((vector_finite k 1 (by norm_num; linarith) _).differentiable one_ne_zero _).hasFDerivAt.hasFDerivWithinAt.congr
      he.symm (he hm).symm)

end Dust.Spectral.Spatial
