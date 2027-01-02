import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace Dust.Spectral

variable {E F D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace D] [T2Space D]

/-- A continuous linear distribution-valued map that lands in an embedded Banach
space is bounded into that Banach space. No continuous inverse to j is required. -/
theorem graph_lift (j : F →L[ℝ] D) (hj : Function.Injective j) (T : E →L[ℝ] D)
    (ht : ∀ x, ∃ y, j y = T x) : ∃ S : E →L[ℝ] F, ∀ x, j (S x) = T x := by
  choose g hg using ht
  let L : E →ₗ[ℝ] F := {
    toFun := g
    map_add' := by
      intro x y
      apply hj
      rw [hg, map_add, map_add, hg, hg]
    map_smul' := by
      intro c x
      apply hj
      rw [hg, map_smul, map_smul, hg]
      rfl
  }
  have hc : Continuous L := by
    apply L.continuous_of_isClosed_graph
    have he : (L.graph : Set (E × F)) = {p | T p.1 = j p.2} := by
      ext p
      change p.2 = g p.1 ↔ T p.1 = j p.2
      rw [← hg, hj.eq_iff, eq_comm]
    rw [he]
    exact isClosed_eq (T.continuous.comp continuous_fst) (j.continuous.comp continuous_snd)
  exact ⟨⟨L, hc⟩, hg⟩

end Dust.Spectral
#print axioms Dust.Spectral.graph_lift
