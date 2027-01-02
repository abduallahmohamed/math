import Ring.ThinDerivative
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Dust.Finite

def diffForce (ε S a b x z v u w : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, variation ε S a b x z v u w t

theorem diff_bound {ε S x z a b v u w L : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    (hr : 1 / 2 ≤ S) (hr' : 1 / 2 ≤ S + ε*x) (hs₁ : S ≤ 2) (hs₂ : S+ε*x ≤ 2)
    (hu : a^2+b^2 ≤ 1) (hd : 0 < x^2+z^2) (hl : 0 < L)
    (hv : |v| ≤ L) (hvx : |u| ≤ L*√(x^2+z^2)) (hvz : |w| ≤ L*√(x^2+z^2)) :
    ‖diffForce ε S a b x z v u w‖ ≤ 92 * π * L / √(x^2+z^2) := by
  unfold diffForce
  let A := ε * √(x^2 + z^2)
  have ha : 0 < A := by unfold A; positivity
  have hlo : ∀ t ∈ Ioc (0 : ℝ) 1, (A+t)^2 ≤ 2 * sep ε S x z t := by
    intro t ht
    have e : A^2 = ε^2 * (x^2 + z^2) := by
      rw [show A = _ from rfl, mul_pow, Real.sq_sqrt hd.le]
    have e₁ : 1 ≤ 4 * S * (S + ε*x) := by
      linarith only [mul_le_mul hr hr' (by norm_num) (by linarith)]
    have e₂ : t^2 ≤ chord t := pow_le_pow_left₀ ht.1.le (le_sin_mul ht.1.le ht.2) 2
    unfold sep
    unfold chord at e₂ ⊢
    linarith only [e, sq_nonneg (A-t), e₂, mul_le_mul_of_nonneg_right e₁ (sq_nonneg
      (sin (π / 2 * t)))]
  have hi : IntegrableOn (fun t => 2*(46*π*ε*L)/(A+t)^2) (Ioc (0 : ℝ) 1) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun _ ht => pow_ne_zero 2 (add_pos_of_pos_of_nonneg ha ht.1).ne')
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hi ?_).trans ?_
  swap
  · refine (primitive ha (by positivity)).trans ?_
    dsimp [A]
    apply le_of_eq
    field_simp
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := pow_pos (add_pos ha ht.1) 2
    have hs : 0 < sep ε S x z t := by linarith only [hp, hlo t ht]
    apply (variation_bound hε he hr hs₁ hr' hs₂ hu hs hv hvx hvz).trans
    rw [div_le_div_iff₀ hs hp]
    linarith only [mul_le_mul_of_nonneg_left (hlo t ht) (show 0 ≤ 46*π*ε*L by positivity)]

end Dust.Finite
#print axioms Dust.Finite.diff_bound
