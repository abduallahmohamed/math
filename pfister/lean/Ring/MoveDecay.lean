import Ring.MovingKernel

noncomputable section
open Filter Topology
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma radial_sup_bound (p : Space) : radial p ≤ 2 * ‖p‖ := by
  have h (i : Fin 3) : (p i)^2 ≤ ‖p‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm p i) 2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [radiusSq,Dust.xy,Matrix.cons_val_zero,Matrix.cons_val_one]
  nlinarith [h 0,h 1,h 2]

lemma moved_radial_bound (L : SpaceChange E) {v : E} (hv : L.cost * ‖v‖ < 1) (p : Space) :
    1 + radial (movedPoint L v p) ≤ (3 + 2*‖L.u v 0‖) * (1 + radial p) := by
  have hl := (change_lip L v).dist_le_mul p 0
  rw [dist_eq_norm,dist_zero_right] at hl
  have hp : ‖L.u v p - L.u v 0‖ ≤ radial p :=
    hl.trans ((mul_le_of_le_one_left (norm_nonneg _) hv.le).trans (space_norm_le_radial p))
  unfold movedPoint
  nlinarith [radial_add_le p (L.u v p),radial_sup_bound (L.u v p),
    norm_sub_norm_le (L.u v p) (L.u v 0),
    mul_nonneg (norm_nonneg (L.u v 0)) (radius_nn p),norm_nonneg (L.u v 0)]

lemma moved_weight_bound (L : SpaceChange E) {v : E} (hv : L.cost * ‖v‖ < 1) (p : Space) :
    massWeight p ≤ (3 + 2*‖L.u v 0‖)^4 * massWeight (movedPoint L v p) := by
  have hp := radius_nn p
  have hm := radius_nn (movedPoint L v p)
  have he : (1 + radial p)⁻¹ ≤ (3 + 2*‖L.u v 0‖) * (1 + radial (movedPoint L v p))⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact moved_radial_bound L hv p
  simpa only [massWeight,mul_pow] using pow_le_pow_left₀ (by positivity) he 4

theorem moving_decay (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ b : spatialAmp, Continuous (movingDensity L v b) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |movingDensity L v b x| ≤ C * massWeight x := by
  have ht : ∀ᶠ v in 𝓝 (0:E), L.cost * ‖v‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [ht,moved_regular L,movingDensity_apply L] with v hv hr he
  let k : NNReal := ⟨L.cost * ‖v‖,mul_nonneg L.nonneg (norm_nonneg _)⟩
  have hk : k < 1 := NNReal.coe_lt_coe.mp hv
  have hu : LipschitzWith k (L.u v) := change_lip L v
  have hl : AntilipschitzWith (1-k)⁻¹ (movedPoint L v) := by
    have h := AntilipschitzWith.id.add_lipschitzWith hu (by simpa only [inv_one] using hk)
    simp only [inv_one,id_eq] at h
    exact h
  have hi := (hl.to_rightInverse (Function.rightInverse_invFun hr.1.surjective)).continuous
  intro b
  constructor
  · have hw : Continuous massWeight := by
      unfold massWeight
      exact ((continuous_const.add radial_cont).inv₀
        (fun p => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (radius_nn p)))).pow 4
    exact (hw.comp hi).mul (b.continuous.comp hi)
  refine ⟨‖b‖ * (3 + 2*‖L.u v 0‖)^4,by positivity,?_⟩
  intro x
  obtain ⟨p,rfl⟩ := hr.1.surjective x
  rw [he,abs_mul,abs_of_nonneg (massWeight_nn p),mul_comm (massWeight p),mul_assoc]
  exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact b.norm_coe_le_norm p)
    (moved_weight_bound L hv p) (massWeight_nn p) (norm_nonneg _)

end Dust.Spectral
