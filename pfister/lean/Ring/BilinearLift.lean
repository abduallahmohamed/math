import Ring.GraphLift
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
namespace Dust.Spectral
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace D] [T2Space D]

/-- First lift each section, then use symmetry to close the operator-valued graph. -/
theorem bilinear_lift (j : E →L[ℝ] D) (hj : Function.Injective j)
    (T : E → E →L[ℝ] D) (hs : ∀ x y, T x y = T y x)
    (ht : ∀ x y, ∃ z, j z = T x y) :
    ∃ S : E →L[ℝ] E →L[ℝ] E, ∀ x y, j (S x y) = T x y := by
  choose g hg using fun x => graph_lift j hj (T x) (ht x)
  have comm (x y : E) : g x y = g y x :=
    hj ((hg x y).trans ((hs x y).trans (hg y x).symm))
  let L : E →ₗ[ℝ] E →L[ℝ] E := {
    toFun := g
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro z
      rw [comm,map_add,add_apply,comm x z,comm y z]
    map_smul' := by
      intro r x
      apply ContinuousLinearMap.ext
      intro z
      simp only [RingHom.id_apply,smul_apply,comm (r • x) z,comm x z,map_smul]
  }
  have hc : Continuous L := by
    apply L.continuous_of_isClosed_graph
    have he : (L.graph : Set (E × (E →L[ℝ] E))) = ⋂ y : E, {p | p.2 y = g y p.1} := by
      ext p
      change p.2 = g p.1 ↔ _
      simp only [Set.mem_iInter,Set.mem_ofPred_eq]
      constructor
      · intro h y
        rw [h, comm]
      intro h
      exact ContinuousLinearMap.ext fun y => (h y).trans (comm _ _)
    rw [he]
    exact isClosed_iInter fun y => isClosed_eq (((ContinuousLinearMap.apply ℝ E y).continuous).comp continuous_snd)
      ((g y).continuous.comp continuous_fst)
  exact ⟨⟨L,hc⟩,hg⟩

end Dust.Spectral
#print axioms Dust.Spectral.bilinear_lift
