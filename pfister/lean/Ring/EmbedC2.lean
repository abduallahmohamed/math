import Ring.EmbedC1

noncomputable section
open MeasureTheory FourierTransform
open scoped InnerProductSpace
namespace Dust.Spectral
set_option maxHeartbeats 1000000

private lemma norm_by_axes (p : Plane) :
    ‖p‖ ≤ |⟪axes 0, p⟫_ℝ| + |⟪axes 1, p⟫_ℝ| := by
  have h := norm_sum_le (Finset.univ : Finset (Fin 2)) (fun i => ⟪axes i, p⟫_ℝ • axes i)
  rw [axes.sum_repr' p, Fin.sum_univ_two] at h
  simpa only [norm_smul, axes.norm_eq_one, mul_one, Real.norm_eq_abs] using h

/-- Each spatial derivative consumes one order of the frequency weight. -/
theorem embed_moment (n : ℕ) {r : ℝ} (h : 1 < r) (hr : 1 < r - n) (x : Coeff) :
    Integrable (fun p => ‖p‖^n * ‖specL h x p‖) := by
  induction n generalizing r x with
  | zero => simpa using (l1_int (specL h x)).norm
  | succ n ih =>
    rw [Nat.cast_succ] at hr
    have h' : 1 < r-1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi (i : Fin 2) :
        Integrable (fun p => |⟪axes i, p⟫_ℝ| * (‖p‖^n * ‖specL h x p‖)) := by
      let g := specL h' (partialOp r i x)
      have hg := deriv_freq (specL_eq h x) (axes i) (g := g) (by
        rw [← (partial_exists r (axes i)).choose_spec]
        exact specL_eq h' (partialOp r i x))
      apply ((ih h' (by linarith) (partialOp r i x)).const_mul (2*Real.pi)⁻¹).congr
      filter_upwards [hg] with p hp
      change (2*Real.pi)⁻¹ * (‖p‖^n * ‖g p‖) = _
      rw [hp]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp
    apply ((hi 0).add (hi 1)).mono'
    · exact (continuous_norm.pow _).aestronglyMeasurable.mul
        (l1_int (specL h x)).norm.aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖p‖^(n+1) * ‖specL h x p‖),
        pow_succ',mul_assoc,Pi.add_apply,← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_by_axes p) (by positivity)

/-- Smoothness of plane representatives at every finite order below r−1. -/
theorem embed_finite (n : ℕ) {r : ℝ} (hr : 1 < r - n) (x : Coeff) :
    ContDiff ℝ n (fun p => sobolevEmbed (show 1 < r by
      linarith [Nat.cast_nonneg (α := ℝ) n]) x p) := by
  have h : 1 < r := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf : ContDiff ℝ n (𝓕 (specL h x : Plane → ℂ)) := by
    apply Real.contDiff_fourier (N := n)
    intro k hk
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
    exact embed_moment k h (by linarith) x
  simp only [embed_frequency, Real.fourierInv_eq_fourier_neg]
  exact hf.comp contDiff_id.neg

theorem embed_c2 {r : ℝ} (hr : 1 < r-2) (x : Coeff) :
    ContDiff ℝ 2 (fun p => sobolevEmbed (show 1 < r by linarith) x p) := by
  simpa using embed_finite 2 (r := r) (by norm_num; exact hr) x

end Dust.Spectral
