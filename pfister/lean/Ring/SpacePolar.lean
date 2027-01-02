import Ring.NewtonAsymptotic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open MeasureTheory Set
namespace Dust.Spectral
set_option maxHeartbeats 850000

/-- Polar coordinates for the physical Cartesian measure. Use the Euclidean
sphere even though the chart's function type carries the maximum norm. -/
theorem space_polar {f : Space → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioi (0:ℝ), r^2 * f (r • θ.val.ofLp))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let g : E → ℝ := fun x => f x.ofLp
  have hg : Integrable g μ :=
    ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hn : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton _).compl
  have hi := (integrableOn_iff_comap_subtypeVal hn).mp hg.integrableOn
  have he := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
    μ.measurePreserving_homeomorphUnitSphereProd
  have hp := (he.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hd : Module.finrank ℝ E - 1 = 2 := by simp [E]
  calc
    _ = ∫ x, g x ∂μ :=
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp' f).symm
    _ = ∫ x : ({0}ᶜ : Set E), g x.val ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap hn g,restrict_compl_singleton]
    _ = ∫ p : Metric.sphere (0:E) 1 × Ioi (0:ℝ), g (p.2.val • p.1.val)
        ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) :=
      (he.integral_comp' (g ∘ Subtype.val)).symm
    _ = _ := by
      rw [integral_prod (fun p : Metric.sphere (0:E) 1 × Ioi (0:ℝ) => g (p.2.val • p.1.val)) hp,hd]
      apply integral_congr_ae
      filter_upwards with θ
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun r => Real.toNNReal (r^2) • g (r • θ.val)]
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro r _hr
        dsimp only
        rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg r)]
        rfl
      · exact (measurable_subtypeVal.pow_const _).real_toNNReal

end Dust.Spectral
