import Ring.Target
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open MeasureTheory
namespace Dust.Spectral

/-- The Cartesian chart has the maximum norm, bounded by the Euclidean radius. -/
lemma space_norm_le_radial (x : Dust.Space) : ‖x‖ ≤ Dust.radial x := by
  rw [pi_norm_le_iff_of_nonneg (show 0 ≤ Dust.radial x from Real.sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  fin_cases i <;> simp [radiusSq,Dust.xy] <;>
    nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

theorem radial_decay : Integrable (fun x : Dust.Space => (1 + Dust.radial x)⁻¹ ^ 4) := by
  have hd : (Module.finrank ℝ Dust.Space : ℝ) < ((4:ℕ):ℝ) := by
    norm_num [Dust.Space]
  refine (integrable_one_add_norm (μ:=volume) hd).mono' ?_ (Filter.Eventually.of_forall ?_)
  · apply Measurable.aestronglyMeasurable
    simp only [Dust.radial,radiusSq,Dust.xy]
    fun_prop
  intro x
  have hr := (norm_nonneg x).trans (space_norm_le_radial x)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_natCast,inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (space_norm_le_radial x) _) _)

end Dust.Spectral
