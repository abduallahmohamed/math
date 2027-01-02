import Ring.LocalChart

noncomputable section
open Real
namespace Dust.Finite

variable {p q : XY} {u : XY → XY} {k : NNReal}

/-- The active cutoff band has a uniform gap from the support of the sources. -/
theorem band_gap (hp : fderiv ℝ diskCutoff p ≠ 0) (hq : q.1^2+q.2^2 ≤ 9/4) :
    1/3 < ‖p-q‖ := by
  by_contra! hn
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
    Prod.fst_sub,Prod.snd_sub] at hn
  have aux (a b : ℝ) (h : |a-b| ≤ 1/3) : 3*a^2 ≤ 4*b^2 + 4/3 := by
    have h' : (a-b)^2 ≤ 1/9 := by nlinarith [sq_abs (a-b),abs_nonneg (a-b)]
    nlinarith [sq_nonneg (3*a-4*b)]
  apply hp
  apply diskCutoff_deriv_zero
  left
  linarith [aux _ _ hn.1, aux _ _ hn.2]

theorem SmallChange.band_separation (h : SmallChange u k)
    (hp : fderiv ℝ diskCutoff p ≠ 0) (hq : q.1^2+q.2^2 ≤ 9/4) :
    (1-(k : ℝ))/3 < ‖deform u p-deform u q‖ := by
  have hk : (k : ℝ) < 1 := NNReal.coe_lt_coe.mpr h.small
  have hi := h.inverse_lip.dist_le_mul (deform u p) (deform u q)
  rw [h.left p,h.left q,dist_eq_norm,dist_eq_norm,NNReal.coe_inv,NNReal.coe_sub h.small.le,
      NNReal.coe_one] at hi
  have h' := (lt_inv_mul_iff₀ (sub_pos.mpr hk)).mp ((band_gap hp hq).trans_le hi)
  linarith

theorem norm_le_radial (a b : XY) :
    ‖a-b‖ ≤ √((a.1-b.1)^2+(a.2-b.2)^2) := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub]
  constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;> nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]

theorem SmallChange.band_inverse_bound (h : SmallChange u k)
    (hp : fderiv ℝ diskCutoff p ≠ 0) (hq : q.1^2+q.2^2 ≤ 9/4) :
    invRadius (deform u q) (deform u p) < 3 / (1-(k : ℝ)) := by
  have hk : (k : ℝ) < 1 := NNReal.coe_lt_coe.mpr h.small
  have hb := (h.band_separation hp hq).trans_le (norm_le_radial _ _)
  have hd := lt_trans (by linarith : 0 < (1-(k : ℝ))/3) hb
  unfold invRadius
  rw [div_lt_div_iff₀ hd (sub_pos.mpr hk)]
  linarith

end Dust.Finite
#print axioms Dust.Finite.SmallChange.band_separation
#print axioms Dust.Finite.SmallChange.band_inverse_bound
