import Ring.SpatialClassical

noncomputable section
open MeasureTheory Filter
namespace Dust.Spectral.Spatial

/-- Multiplication by a continuous compact cutoff maps bounded amplitudes to L². -/
theorem cut_l2_exists {χ : Space → ℝ} (hd : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ T : spatialAmp →L[ℝ] Coeff, ∀ b, T b =ᵐ[volume] fun p : Domain =>
      ((χ p.ofLp * b p.ofLp : ℝ) : ℂ) := by
  have hχ : MemLp χ 2 volume := hd.memLp_of_hasCompactSupport hc
  let f := fun (b : spatialAmp) (x : Space) => χ x * b x
  have h (b : spatialAmp) (x : Space) : ‖f b x‖ ≤ ‖‖b‖ * χ x‖ := by
    unfold f
    rw [norm_mul,norm_mul,norm_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _)
  have hm (b : spatialAmp) : MemLp (f b) 2 volume :=
    (hχ.const_mul ‖b‖).of_le
      (hd.mul b.continuous).aestronglyMeasurable
      (Eventually.of_forall (h b))
  let A : spatialAmp →ₗ[ℝ] Lp ℝ 2 (volume : Measure Space) := {
    toFun := fun b => (hm b).toLp _
    map_add' := by
      intro b c
      apply Lp.ext
      filter_upwards [(hm (b+c)).coeFn_toLp,Lp.coeFn_add ((hm b).toLp _) ((hm c).toLp _),
        (hm b).coeFn_toLp,(hm c).coeFn_toLp] with x hx he hb hc
      rw [hx,he,Pi.add_apply,hb,hc]
      simp [f,mul_add]
    map_smul' := by
      intro c b
      apply Lp.ext
      filter_upwards [(hm (c • b)).coeFn_toLp,Lp.coeFn_smul c ((hm b).toLp _),
        (hm b).coeFn_toLp] with x hx he hb
      rw [hx,RingHom.id_apply,he,Pi.smul_apply,hb]
      simp [f,mul_left_comm]
  }
  let w := hχ.toLp _
  have ha (b : spatialAmp) : ‖A b‖ ≤ ‖w‖ * ‖b‖ := by
    have he : ‖A b‖ ≤ ‖‖b‖ • w‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(hm b).coeFn_toLp,Lp.coeFn_smul ‖b‖ w,hχ.coeFn_toLp]
        with x hb hs hw
      change ‖(hm b).toLp _ x‖ ≤ _
      rw [hb,hs,Pi.smul_apply]
      unfold w
      rw [hw]
      exact h b x
    rwa [norm_smul,norm_norm,mul_comm] at he
  refine ⟨toCoeff.comp (A.mkContinuous _ ha),fun b => ?_⟩
  apply (toCoeff_ae (A b)).trans
  filter_upwards [(PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
    (hm b).coeFn_toLp] with p hp
  exact congrArg Complex.ofReal hp

end Dust.Spectral.Spatial
