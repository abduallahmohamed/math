import Ring.LimitPoisson

open MeasureTheory Set Real
namespace Dust.Spectral

lemma spin_preserving (θ : ℝ) : MeasurePreserving (spin θ) volume volume := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1]
  have hd : M.det = 1 := by
    simp [M, Matrix.det_fin_three]
    nlinarith [sin_sq_add_cos_sq θ]
  have he : spin θ = ⇑M.mulVecLin := by
    funext x i
    change spin θ x i = (M.mulVec x) i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      spin, rotation, Dust.xy, sub_eq_add_neg]
  rw [he]
  refine ⟨M.mulVecLin.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd]; norm_num)]
  simp [hd]

lemma integral_spin {f : Space → ℝ} (hm : Measurable f) (θ : ℝ) :
    (∫ y, f (spin θ y)) = ∫ y, f y := by
  have h := spin_preserving θ
  rw [← integral_map h.measurable.aemeasurable hm.aestronglyMeasurable, h.map_eq]

/-- Average over a full turn with angle πt. -/
theorem spin_average {f : Space → ℝ} (hf : Integrable f) (hm : Measurable f) :
    (2:ℝ) * (∫ y, f y) = ∫ y, ∫ t in Ioc (-1:ℝ) 1, f (spin (π*t) y) := by
  have hcont : Continuous (fun p : ℝ × Space => spin (π*p.1) p.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [spin, rotation, Dust.xy] <;> fun_prop
  have hp : Integrable (Function.uncurry fun t y => f (spin (π*t) y))
      ((volume.restrict (Ioc (-1:ℝ) 1)).prod volume) := by
    apply (integrable_prod_iff (hm.comp hcont.measurable).aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun t =>
        ((spin_preserving (π*t)).integrable_comp hm.aestronglyMeasurable).mpr hf
    · change Integrable (fun t => ∫ y, ‖f (spin (π*t) y)‖) _
      simp_rw [integral_spin hm.norm]
      exact integrable_const _
  rw [← integral_integral_swap hp]
  simp_rw [integral_spin hm]
  rw [setIntegral_const, volume_real_Ioc, smul_eq_mul]
  norm_num

end Dust.Spectral
