import Ring.WithDensity

noncomputable section
open MeasureTheory Filter Topology
namespace Dust.Finite

/-- A uniform L¹ estimate in space permits integration against the finite label measure. -/
lemma sections {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set XY} {T : α → XY → ℝ} {C : ℝ}
    (ht : StronglyMeasurable (Function.uncurry T))
    (hi : ∀ y, IntegrableOn (T y) s) (hb : ∀ y, (∫ p in s, ‖T y p‖) ≤ C) :
    (∀ᵐ p ∂volume.restrict s, Integrable (fun i => T i p) μ) ∧
    IntegrableOn (fun p => ∫ i, T i p ∂μ) s := by
  have h : Integrable (Function.uncurry T) (μ.prod (volume.restrict s)) := by
    refine (integrable_prod_iff ht.aestronglyMeasurable).mpr ⟨ae_of_all μ hi, ?_⟩
    refine (integrable_const C).mono' ht.norm.integral_prod_right'.aestronglyMeasurable ?_
    refine ae_of_all μ fun y => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb y
  exact ⟨h.prod_left_ae, h.integral_prod_right⟩

/-- The test derivative vanishes everywhere outside the closed support disk. -/
lemma restrict_probe {s : Set XY} {R : ℝ} {f : XY → ℝ}
    (hs : MeasurableSet s) (h : ∀ p : XY, p.1^2+p.2^2 ≤ R^2 → p ∈ s)
    (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → f p = 0) (T : XY → ℝ)
    (hT : ∀ p, fderiv ℝ f p = 0 → T p = 0) :
    (∫ p, T p) = ∫ p in s, T p := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ s
  · rw [Set.indicator_of_mem hp]
  rw [Set.indicator_of_notMem hp]
  apply hT
  have hl := lt_of_not_ge (mt (h p) hp)
  have c : Continuous (fun q : XY => q.1^2+q.2^2) := by fun_prop
  have ht : f =ᶠ[𝓝 p] (fun _ => (0:ℝ)) :=
    (c.continuousAt.eventually (lt_mem_nhds hl)).mono fun q hq => hz q hq.le
  simp [ht.fderiv_eq (𝕜 := ℝ)]
end Dust.Finite

#print axioms Dust.Finite.sections
#print axioms Dust.Finite.restrict_probe
