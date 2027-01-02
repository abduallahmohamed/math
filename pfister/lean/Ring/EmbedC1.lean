import Ring.ChartDerivative

noncomputable section
open MeasureTheory FourierTransform
open scoped InnerProductSpace
namespace Dust.Spectral

set_option maxHeartbeats 1000000

private lemma norm_le_axes (p : Plane) :
    ‖p‖ ≤ |⟪axes 0, p⟫_ℝ| + |⟪axes 1, p⟫_ℝ| := by
  have h := norm_sum_le (Finset.univ : Finset (Fin 2)) (fun i => ⟪axes i, p⟫_ℝ • axes i)
  rw [axes.sum_repr' p, Fin.sum_univ_two] at h
  simpa only [norm_smul, axes.norm_eq_one, mul_one, Real.norm_eq_abs] using h

private lemma axis_moment {r : ℝ} (hr : 1 < r-1) (h : 1 < r) (x : Coeff) (i : Fin 2) :
    Integrable (fun p => |⟪axes i, p⟫_ℝ| * ‖specL h x p‖) := by
  let g := specL hr (partialOp r i x)
  have hg := deriv_freq (specL_eq h x) (axes i) (g := g) (by
    rw [← (partial_exists r (axes i)).choose_spec]
    exact specL_eq hr (partialOp r i x))
  apply ((l1_int g).norm.const_mul (2 * Real.pi)⁻¹).congr
  filter_upwards [hg] with p hp
  rw [hp]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  field_simp

/-- One extra Sobolev order gives a continuous first derivative on the plane. -/
theorem embed_c1 {r : ℝ} (hr : 1 < r-1) (x : Coeff) :
    ContDiff ℝ 1 (fun p => sobolevEmbed (show 1 < r by linarith) x p) := by
  have h : 1 < r := by linarith
  let a := specL h x
  have hm : Integrable (fun p => ‖p‖ * ‖a p‖) := by
    apply ((axis_moment hr h x 0).add (axis_moment hr h x 1)).mono'
    · exact continuous_norm.aestronglyMeasurable.mul (l1_int a).norm.aestronglyMeasurable
    · filter_upwards with p
      simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Pi.add_apply, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_axes p) (norm_nonneg _)
  have hf : ContDiff ℝ 1 (𝓕 (a : Plane → ℂ)) := by
    apply Real.contDiff_fourier (N := 1)
    intro n hn
    have hn' : n ≤ 1 := by exact_mod_cast hn
    interval_cases n
    · simpa using (l1_int a).norm
    · simpa using hm
  simp only [embed_frequency, Real.fourierInv_eq_fourier_neg]
  exact hf.comp contDiff_id.neg

end Dust.Spectral
#print axioms Dust.Spectral.embed_c1
