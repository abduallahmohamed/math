import Ring.PointRing

noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Set
open scoped ContDiff
namespace Dust.Spectral

theorem integrate_family {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {F : XY → C(K,ℝ)} {p : XY} (hf : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (fun x => ∫ y, F x y ∂μ) p := by
  have hi (f : C(K,ℝ)) : Integrable f μ :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  let L : C(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_const_mul c f }
  have hb (f : C(K,ℝ)) : ‖L f‖ ≤ μ.real univ * ‖f‖ := by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ f.norm_coe_le_norm)
  exact (L.mkContinuous _ hb).contDiff.contDiffAt.comp p hf

lemma density_finite : IsFiniteMeasure (labelMass (closedRegion (3/2)) (posWeight density)) :=
  label_finite (measurableSet_closedRegion _)
    (Integrable.pos_part (Dust.Clock.density_smooth.continuous.continuousOn.integrableOn_compact
      (compact_closedRegion _)))

lemma neg_density_finite :
    IsFiniteMeasure (labelMass (closedRegion (3/2)) (posWeight (-density))) :=
  label_finite (measurableSet_closedRegion _)
    (Integrable.pos_part (Dust.Clock.density_smooth.continuous.neg.continuousOn.integrableOn_compact
      (compact_closedRegion _)))

end Dust.Spectral
#print axioms Dust.Spectral.integrate_family
#print axioms Dust.Spectral.density_finite
#print axioms Dust.Spectral.neg_density_finite
