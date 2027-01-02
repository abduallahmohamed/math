import Ring.PatchArithmetic
import Ring.ScaledPrincipal

open Filter Topology
namespace Dust.Spectral.Spatial

variable {s r : ℝ} {hs : 3/2 < s}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- The inverse metric correction supplies the fourth power of decay
when contracted with the physical Hessian. -/
theorem patch_trace {G : E → Metric} {I : E → Space → Tensor} {P : E → Space → Space}
    (hI : ∀ i j, LocalPatch hs 1 r x (fun y p => Dust.flat i j - I y p i j))
    (hD : ∀ a b i j, LocalPatch hs 3 r x
      (fun y p => partialD a (partialD b (fun z => G y z i j)) (P y p)))
    (i j : Index) : LocalPatch hs 4 r x
      (fun y p => metricTraceD2 (G y) Dust.flat i j (P y p) -
        metricTraceD2 (G y) (I y p) i j (P y p)) := by
  let term := fun (a b : Index) (y : E) (p : Space) =>
    (Dust.flat a b - I y p a b) * partialD a (partialD b (fun z => G y z i j)) (P y p)
  have h : LocalPatch hs 4 r x (∑ a, ∑ b, term a b) := by
    apply LocalPatch.sum
    intro a _
    apply LocalPatch.sum
    intro b _
    exact (hI a b).mul (hD a b i j)
  apply h.congr
  filter_upwards with y
  funext p
  simp only [Finset.sum_apply,term,sub_mul,Finset.sum_sub_distrib,metricTraceD2]

end Dust.Spectral.Spatial
