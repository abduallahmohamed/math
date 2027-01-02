import Ring.SpatialCutL2
import Ring.TraceEnergy

noncomputable section
open MeasureTheory
namespace Dust.Spectral.Spatial

private lemma cut_energy_bound {χ : Space → ℝ} (hd : Continuous χ) (hc : HasCompactSupport χ)
    (b : spatialAmp) {x : Coeff} (hx : LocalRep 0 x (fun p => χ p * b p)) :
    ‖x‖ ≤ Real.sqrt (∫ p, (χ p)^2) * ‖b‖ := by
  have hχ : Integrable (fun p => (χ p)^2) := by
    simp only [sq]
    exact (hd.mul hd).integrable_of_hasCompactSupport hc.mul_right
  have hb : Integrable (fun p => (χ p * b p)^2) := by
    simp only [sq]
    have ht : HasCompactSupport (fun p => χ p * b p) := hc.mul_right
    exact ((hd.mul b.continuous).mul (hd.mul b.continuous)).integrable_of_hasCompactSupport
      ht.mul_right
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [rep_energy hx,mul_pow,Real.sq_sqrt (integral_nonneg fun p => sq_nonneg (χ p)),
    ← integral_mul_const]
  apply integral_mono hb (hχ.mul_const _)
  intro p
  change (χ p * b p)^2 ≤ (χ p)^2 * ‖b‖^2
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sq_le_sq,abs_of_nonneg (norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm p

private theorem cut_amplitude (hs : 3/2 < (4:ℝ)) :
    ∃ B : Coeff →L[ℝ] spatialAmp, (∀ x p, B x p = scalar hs x p) ∧
      ∀ x, ‖B x‖ ≤ ‖sobolevEmbed hs‖ * ‖x‖ := by
  let S := sobolevEmbed hs
  let f (x : Coeff) : C(Space,ℝ) := ⟨scalar hs x, scalar_continuous hs x⟩
  have h (x : Coeff) (p : Space) : ‖f x p‖ ≤ ‖S‖ * ‖x‖ := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (S x (WithLp.toLp 2 p))).trans
      (((S x).norm_coe_le_norm _).trans (S.le_opNorm x))
  let g (x : Coeff) := BoundedContinuousFunction.mkOfBound (f x)
    (‖S‖ * ‖x‖ + ‖S‖ * ‖x‖) (fun p q => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (h x p) (h x q)))
  let B : Coeff →ₗ[ℝ] spatialAmp := {
    toFun := g
    map_add' := by
      intro x y
      ext p
      change scalar hs (x+y) p = scalar hs x p + scalar hs y p
      simp [scalar]
    map_smul' := by
      intro c x
      ext p
      change scalar hs (c • x) p = c • scalar hs x p
      simp [scalar, Complex.real_smul]
  }
  have hb (x : Coeff) : ‖B x‖ ≤ ‖S‖ * ‖x‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (h x)
  exact ⟨B.mkContinuous _ hb, fun _ _ => rfl, hb⟩

theorem cut_recover {χ : Space → ℝ} (hd : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ T : Coeff →L[ℝ] Coeff,
      (∀ x, LocalRep 0 (T x) (fun p => χ p * (sobolevEmbed (s:=4) (by norm_num) x
        (WithLp.toLp 2 p)).re)) ∧
      ‖T‖ ≤ Real.sqrt (∫ p, (χ p)^2) * ‖sobolevEmbed (s:=4) (by norm_num)‖ := by
  obtain ⟨A,hA⟩ := cut_l2_exists hd hc
  obtain ⟨B,he,hB⟩ := cut_amplitude (by norm_num)
  have hrep (b : spatialAmp) : LocalRep 0 (A b) (fun p => χ p * b p) := rep_zero (hA b)
  refine ⟨A.comp B,?_,?_⟩
  · intro x
    rw [ContinuousLinearMap.comp_apply]
    have hr := hrep (B x)
    simp only [he] at hr
    exact hr
  refine (A.comp B).opNorm_le_bound (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  intro x
  rw [mul_assoc,ContinuousLinearMap.comp_apply]
  exact (cut_energy_bound hd hc (B x) (hrep (B x))).trans
    (mul_le_mul_of_nonneg_left (hB x) (Real.sqrt_nonneg _))

end Dust.Spectral.Spatial
