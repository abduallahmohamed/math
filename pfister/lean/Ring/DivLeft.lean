import Ring.ExtendedBranch
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
namespace Dust.Spectral

private theorem left_on_hilbert {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) {K : NNReal} (ha : AntilipschitzWith K T) :
    ∃ B : F →L[ℝ] E, ∀ x, B (T x) = x := by
  have hc := ha.isClosed_range T.uniformContinuous
  have : CompleteSpace T.range := hc.completeSpace_coe
  let U := T.equivRange ha.injective hc
  refine ⟨U.symm.toContinuousLinearMap.comp T.range.orthogonalProjectionOnto,fun x => ?_⟩
  change U.symm (T.range.orthogonalProjectionOnto (U x : F)) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,U.symm_apply_apply]

/-- A lower bound for the operator into the coefficient pair gives a continuous
left inverse on the full pair space, via the equivalent Hilbert product norm. -/
theorem div_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] Pair) (hc : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖L x‖) :
    ∃ B : Pair →L[ℝ] E, ∀ x, B (L x) = x := by
  obtain ⟨C,hC,hL⟩ := hc
  let U := (WithLp.prodContinuousLinearEquiv 2 ℝ Coeff Coeff).symm
  have ha := L.antilipschitz_of_bound (K := ⟨C,hC.le⟩) hL
  obtain ⟨B,hB⟩ := left_on_hilbert (U.toContinuousLinearMap.comp L) (U.antilipschitzWith.comp ha)
  exact ⟨B.comp U.toContinuousLinearMap,hB⟩

end Dust.Spectral
