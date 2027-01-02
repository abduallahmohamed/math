import Ring.Current

noncomputable section
open MeasureTheory
namespace Dust.Finite

/-- Superpose single-source identities against a finite measure of labels.
The common bound is on the absolute integral, allowing singular kernels. -/
theorem superpose {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {T : α → ℝ × ℝ → ℝ} {J : α → ℝ} {C : ℝ}
    (ht : StronglyMeasurable (Function.uncurry T))
    (hi : ∀ y, Integrable (T y)) (hb : ∀ y, (∫ p, ‖T y p‖) ≤ C)
    (he : ∀ y, (∫ p, T y p) = J y) :
    Integrable (Function.uncurry T) (μ.prod volume) ∧
    (∫ p, ∫ y, T y p ∂μ) = ∫ y, J y ∂μ := by
  have h : Integrable (Function.uncurry T) (μ.prod volume) := by
    refine (integrable_prod_iff ht.aestronglyMeasurable).mpr ⟨ae_of_all μ hi, ?_⟩
    refine (integrable_const C).mono' ht.norm.integral_prod_right'.aestronglyMeasurable ?_
    refine ae_of_all μ fun y => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb y
  refine ⟨h, ?_⟩
  rw [← integral_integral_swap h]
  exact integral_congr_ae (ae_of_all μ he)
end Dust.Finite
#print axioms Dust.Finite.superpose
