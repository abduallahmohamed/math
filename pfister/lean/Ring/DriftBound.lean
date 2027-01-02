import Ring.Flux

noncomputable section
open MeasureTheory Set Real
open scoped ContDiff
namespace Dust.Finite

variable {u : XY → XY} {k : NNReal} {s : Set XY} {ε : ℝ}

def taper (p : XY) := smoothTransition (9-(p.1^2+p.2^2))

theorem taper_smooth : ContDiff ℝ ∞ taper :=
  smoothTransition.contDiff.comp (f := fun p : XY => 9-(p.1^2+p.2^2)) (by fun_prop)

lemma taper_outside {p : XY} (hp : p ∉ closedRegion 3) : taper p = 0 := by
  have hl : (3:ℝ)^2 < p.1^2+p.2^2 := lt_of_not_ge hp
  exact smoothTransition.zero_of_nonpos (by linarith)

theorem taper_preserves (p : XY) : taper p * diskCutoff p = diskCutoff p := by
  by_cases hp : p.1^2+p.2^2 ≤ 8
  · have h : taper p = 1 := smoothTransition.one_of_one_le (by linarith)
    rw [h,one_mul]
  · have h : diskCutoff p = 0 := smoothTransition.zero_of_nonpos (by linarith)
    rw [h,mul_zero]

def driftCoeff (u : XY → XY) (ε : ℝ) (p : XY) :=
  taper p * ((fderiv ℝ (deform u) p).det * ε / radialWeight ε (deform u p))

lemma SmallChange.det_bound (h : SmallChange u k) (p : XY) :
    ‖(fderiv ℝ (deform u) p).det‖ ≤ 5 := by
  have hb (v : XY) (hv : ‖v‖ = 1) : ‖fderiv ℝ u p v‖ ≤ 1 := by
    have hk : (k : ℝ) < 1 := NNReal.coe_lt_coe.mpr h.small
    simpa only [hv,mul_one] using ((fderiv ℝ u p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((h.bound p).trans hk.le) (norm_nonneg v))
  have hx := hb (1,0) (by simp [Prod.norm_def])
  have hz := hb (0,1) (by simp [Prod.norm_def])
  rw [Prod.norm_def,max_le_iff] at hx hz
  rw [det_xy,h.jac]
  simp only [add_apply,ContinuousLinearMap.id_apply,Prod.fst_add,Prod.snd_add,zero_add]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  have aux {a : ℝ} (ha : ‖a‖ ≤ 1) : ‖1+a‖ ≤ 2 := by
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  calc
    _ ≤ (2:ℝ)*2+1*1 := add_le_add
      (mul_le_mul (aux hx.1) (aux hz.2) (norm_nonneg _) (by norm_num))
      (mul_le_mul hz.1 hx.2 (norm_nonneg _) zero_le_one)
    _ = 5 := by norm_num

theorem LocalChart.drift_bound (h : LocalChart u k s) (he : 0 ≤ ε) (he' : ε ≤ 1/24)
    (p : XY) : ‖driftCoeff u ε p‖ ≤ 10 * ε := by
  unfold driftCoeff
  by_cases hp : p ∈ closedRegion 3
  · have hw := weight_positive he he' (p := deform u p) (h.image_small hp).le
    have hpos : 0 < radialWeight ε (deform u p) := by linarith
    rw [norm_mul]
    have ht : ‖taper p‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (show 0 ≤ taper p from smoothTransition.nonneg _)]
      exact smoothTransition.le_one _
    apply (mul_le_of_le_one_left (norm_nonneg _) ht).trans
    rw [norm_div,norm_mul,Real.norm_of_nonneg he,
      Real.norm_of_nonneg hpos.le,div_le_iff₀ hpos]
    apply (mul_le_mul_of_nonneg_right (h.det_bound p) he).trans
    nlinarith
  · rw [taper_outside hp,zero_mul,norm_zero]
    positivity

theorem LocalChart.drift_measurable (h : LocalChart u k s) (ε : ℝ) :
    Measurable (driftCoeff u ε) := by
  have hc : Continuous (fun p => (fderiv ℝ (deform u) p).det) :=
    ContinuousLinearMap.continuous_det.comp (h.forward.continuous_fderiv (by simp))
  exact taper_smooth.continuous.measurable.mul ((hc.measurable.mul_const ε).div
    ((radius_smooth ε).continuous.comp h.forward.continuous).measurable)

theorem labelDrift_eq (u : XY → XY) (ε : ℝ) (F ψ : XY → ℝ) :
    labelDrift u ε F ψ = ∫ p, driftCoeff u ε p * localized u F p * ψ p := by
  apply integral_congr_ae
  filter_upwards with p
  unfold driftCoeff localized
  calc
    _ = (fderiv ℝ (deform u) p).det *
        ((taper p * diskCutoff p * ψ p / radialWeight ε (deform u p)) * (F (deform u p) * ε)) := by
          rw [taper_preserves]
    _ = _ := by ring

end Dust.Finite
#print axioms Dust.Finite.LocalChart.drift_bound
#print axioms Dust.Finite.LocalChart.drift_measurable
#print axioms Dust.Finite.labelDrift_eq
