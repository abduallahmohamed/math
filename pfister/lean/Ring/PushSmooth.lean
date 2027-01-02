import Ring.SignedSource
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Dust.Finite

theorem physical_smooth {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Y : α → XY} {U : XY → Scalar} {A : Set XY}
    (hA : IsOpen A) (hY : Measurable Y) (hK : ∀ i, Y i ∈ closedRegion 2)
    (hU : ContDiffOn ℝ ∞ (fun z : XY × XY => sample id U z.2 z.1) (A ×ˢ closedRegion 2)) :
    ContDiffOn ℝ ∞ (physical μ Y U) A := by
  let f := fun x y : XY => sample id U y x
  have ht : ∀ᵐ y ∂μ.map Y, y ∈ closedRegion 2 :=
    (ae_map_iff hY.aemeasurable (measurableSet_closedRegion 2)).mpr (ae_of_all _ hK)
  have hr := Measure.restrict_eq_self_of_ae_mem ht
  have h : ContDiffOn ℝ ∞ (fun x => ∫ y in closedRegion 2, f x y ∂μ.map Y) A :=
    ContDiffOn.parametric_integral (f := f) hA (compact_closedRegion 2)
      (Subset.rfl) hU (measure_ne_top _ _)
  apply h.congr
  intro p hp
  have hc : ContinuousOn (f p) (closedRegion 2) :=
    hU.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hp,hy⟩)
  have hm := hc.aestronglyMeasurable (μ := μ.map Y) (measurableSet_closedRegion 2)
  rw [hr] at hm
  rw [hr,integral_map hY.aemeasurable hm]
  rfl

end Dust.Finite
#print axioms Dust.Finite.physical_smooth
