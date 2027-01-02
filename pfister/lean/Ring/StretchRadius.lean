import Ring.BandGap

noncomputable section
open Real
namespace Dust.Finite

variable {u : XY → XY} {k : NNReal}

lemma radial_le_twice (q p : XY) :
    √((q.1-p.1)^2+(q.2-p.2)^2) ≤ 2 * ‖q-p‖ := by
  have hx := norm_fst_le (q-p)
  have hz := norm_snd_le (q-p)
  rw [Prod.fst_sub, Real.norm_eq_abs] at hx
  rw [Prod.snd_sub, Real.norm_eq_abs] at hz
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at h1 h2
  nlinarith [sq_nonneg ‖q-p‖]

theorem SmallChange.inv_bound (h : SmallChange u k) (p q : XY) (hne : q ≠ p) :
    invRadius (deform u q) (deform u p) ≤ (2 / (1-(k:ℝ))) * invRadius p q := by
  have hk : (k : ℝ) < 1 := NNReal.coe_lt_coe.mpr h.small
  have hi := h.inverse_lip.dist_le_mul (deform u q) (deform u p)
  rw [h.left q,h.left p,dist_eq_norm,dist_eq_norm,NNReal.coe_inv,NNReal.coe_sub h.small.le,
      NNReal.coe_one] at hi
  have hd := ((le_inv_mul_iff₀ (sub_pos.mpr hk)).mp hi).trans
    ((norm_sub_rev _ _).le.trans (norm_le_radial (deform u p) (deform u q)))
  have hp := (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le (norm_le_radial q p)
  have ht := (mul_pos (sub_pos.mpr hk) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le hd
  unfold invRadius
  rw [div_mul_div_comm,div_le_div_iff₀ ht (mul_pos (sub_pos.mpr hk) hp)]
  nlinarith [mul_le_mul_of_nonneg_left (radial_le_twice q p) (sub_pos.mpr hk).le]

end Dust.Finite
#print axioms Dust.Finite.SmallChange.inv_bound
