import Ring.SymmetricOperator
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach
noncomputable section
namespace Dust.Spectral

theorem small_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ E) [CompleteSpace M] (B G : E →L[ℝ] E)
    (hm : ∀ x ∈ M, B (G x) ∈ M) (hs : ‖B‖ * ‖G‖ < 1)
    (Y : E) (hy : Y ∈ M) : ∃ W ∈ M, W + B (G W) = Y := by
  let T := ((B.comp G).comp M.subtypeL).codRestrict M (fun x => hm x.val x.property)
  have ht : ‖T‖ ≤ ‖B‖ * ‖G‖ := by
    apply T.opNorm_le_bound (by positivity)
    intro x
    exact (B.comp G).le_of_opNorm_le (B.opNorm_comp_le G) x.val
  have hn : ‖-T‖ < 1 := by erw [norm_neg T]; exact ht.trans_lt hs
  have hu : IsUnit (1 - -T) := (Units.oneSub (-T) hn).isUnit
  obtain ⟨w,hw⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 ⟨Y,hy⟩
  rw [sub_neg_eq_add] at hw
  exact ⟨w.val,w.property,congrArg Subtype.val hw⟩

end Dust.Spectral
