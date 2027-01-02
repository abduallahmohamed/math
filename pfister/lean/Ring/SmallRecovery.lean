import Ring.LocalGain
import Mathlib.Analysis.Normed.Ring.Units
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

theorem small_recovery {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E × E →L[ℝ] E) :
    ∃ η : ℝ, 0 < η ∧ ∀ M : E →L[ℝ] E, ‖M‖ < η →
      ∃ B : E →L[ℝ] E, ∀ x y, T (M x,y) = x → B y = x := by
  let A := T.comp (ContinuousLinearMap.inl ℝ E E)
  let D := T.comp (ContinuousLinearMap.inr ℝ E E)
  refine ⟨1 / (‖A‖ + 1),by positivity,?_⟩
  intro M hm
  have h : ‖A.comp M‖ < 1 := by
    apply lt_of_le_of_lt (A.opNorm_comp_le M)
    have hh := (lt_div_iff₀ (by positivity : 0 < ‖A‖ + 1)).mp hm
    nlinarith [norm_nonneg M]
  let L := Units.oneSub (A.comp M) h
  refine ⟨(↑L⁻¹ : E →L[ℝ] E).comp D,?_⟩
  intro x y hx
  have h₁ : A (M x) + D y = x := by
    change T (M x,0) + T (0,y) = x
    rw [← map_add]
    simpa using hx
  have h₂ : D y = (L : E →L[ℝ] E) x := by
    change D y = x - A (M x)
    rw [eq_sub_iff_add_eq,add_comm,h₁]
  rw [ContinuousLinearMap.comp_apply,h₂]
  change ((↑L⁻¹ : E →L[ℝ] E) * ↑L) x = x
  rw [Units.inv_mul]
  rfl

end Dust.Spectral.Spatial
