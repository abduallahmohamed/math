import Ring.MomentBound

noncomputable section
open MeasureTheory Set
namespace Dust.Clock
variable {w f : ℝ → ℝ} {r C : ℝ}

lemma Profile.inner_shift (h : Profile w) (hf : Continuous f) (c : ℝ) (hr : 0 < r) :
    innerMode w (fun s => f s - c) 1 r = innerMode w f 1 r - c := by
  have hc : Continuous (q w) := continuous_const.mul h.cont
  have hi : Continuous (fun s => q w s * s^1) := hc.mul (continuous_id.pow 1)
  calc
    _ = innerMode w f 1 r - innerMode w (fun _ => 1) 1 r * c := by
      simp only [innerMode,moment,mul_sub]
      rw [intervalIntegral.integral_sub (f := fun s => q w s * s^1 * f s) (g := fun s => q w s * s^1 * c) ((hi.mul hf).intervalIntegrable _ _)
        ((hi.mul (continuous_const (y := c))).intervalIntegrable _ _)]
      simp only [mul_one,intervalIntegral.integral_mul_const]
      ring
    _ = _ := by rw [h.inner_translation hr,one_mul]

/-- The endpoint mass gives a strict maximum principle for the first mode. -/
lemma Profile.first_strict (h : Profile w) (hf : Continuous f)
    (hC : ∀ s ∈ Icc 0 2, |f s| ≤ C) (hpC : 0 < C) (hz : f 2 = 0)
    (he : ∀ r ∈ Ioc (0:ℝ) 2,
      outerMode w (fun s => innerMode w f 1 s - f s) 1 r - innerMode w f 1 r = -f r)
    (hr : 0 < r) (hr2 : r ≤ 2) : |f r| < C := by
  let d := fun s => (q w s-2*p w s)/s
  have hp := h.p_pos hr
  have hp2 := h.p_pos (show (0:ℝ) < 2 by norm_num)
  have hs : ∀ s ∈ uIcc r 2, 0 < s := by
    rw [uIcc_of_le hr2]
    exact fun _ ht => hr.trans_le ht.1
  have hd : IntervalIntegrable d volume r 2 := by
    apply ContinuousOn.intervalIntegrable
    intro s ht
    have hc : Continuous (q w) := continuous_const.mul h.cont
    exact ((hc.continuousAt.sub (continuousAt_const.mul (h.radial_cont (hs s ht)))).div
      continuousAt_id (hs s ht).ne').continuousWithinAt
  have heq : (∫ s in r..2, d s) = p w 2 - p w r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s ht => h.radial_deriv (hs s ht)) hd
  have hi : |∫ s in r..2, (q w s-2*p w s)*innerMode w f 1 s/s| ≤ ∫ s in r..2, -d s*C := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hr2 _ (hd.neg.mul_const _)
    filter_upwards with s
    intro ht
    have ht0 := hr.trans ht.1
    have hq : q w s - 2*p w s ≤ 0 :=
      sub_nonpos.mpr ((div_le_iff₀ (h.p_pos ht0)).mp (h.alpha_mem ht0).2)
    have hd0 : 0 ≤ -d s := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hq ht0.le)
    rw [Real.norm_eq_abs, mul_div_right_comm, abs_mul,
      abs_of_nonpos (show d s ≤ 0 from neg_nonneg.mp hd0)]
    apply mul_le_mul_of_nonneg_left _ hd0
    simpa using h.inner_bound hC (by norm_num : 1 ≤ 1) ht0 ht.2
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_neg,heq] at hi
  have hm : moment w f 1 2 = 0 := by
    have he2 := he 2 ⟨by norm_num, le_rfl⟩
    rw [h.pair_identity hf 1 (by norm_num) le_rfl,intervalIntegral.integral_same,hz] at he2
    have hn : (2:ℝ)^1/(2*p w 2) ≠ 0 := by positivity
    simpa using (mul_eq_zero.mp (he2.trans (neg_zero))).resolve_left hn
  have hh := he r ⟨hr,hr2⟩
  rw [h.pair_identity hf 1 hr hr2, hm] at hh
  simp only [Nat.cast_one,one_mul,pow_one,sub_zero] at hh
  rw [← abs_neg,← hh,show r/(r*p w r) = 1/p w r by field_simp,
    one_div,inv_mul_eq_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  linarith [mul_pos hp2 hpC]

lemma Profile.first_zero_of_endpoint (h : Profile w) (hf : Continuous f)
    (hz : f 2 = 0)
    (he : ∀ r ∈ Ioc (0:ℝ) 2,
      outerMode w (fun s => innerMode w f 1 s - f s) 1 r - innerMode w f 1 r = -f r) :
    ∀ r ∈ Icc (0:ℝ) 2, f r = 0 := by
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)) hf.abs.continuousOn
  have hC : ∀ r ∈ Icc (0:ℝ) 2, |f r| ≤ |f t| := fun _ hr => hmax hr
  have hn : |f t| ≤ 0 := by
    by_contra! hp
    rcases ht.1.eq_or_lt with heq|hlt
    · obtain ⟨c,hc⟩ := h.pair_core hf 1
      have hc' : Ioc (0:ℝ) (1/3) ⊆ {r | f r = -c} := by
        intro r hr
        have he' := he r ⟨hr.1,by linarith [hr.2]⟩
        rw [hc r hr.1 hr.2,pow_one,div_self hr.1.ne',one_mul] at he'
        change f r = -c; linarith
      have hc'' := closure_minimal hc' (isClosed_eq hf continuous_const)
      rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1/3)] at hc''
      have he0 : f t = -c := hc'' ⟨heq.le,by linarith⟩
      have he1 : f (1/3) = -c := hc'' ⟨by norm_num,le_rfl⟩
      exact (h.first_strict hf hC hp hz he (by norm_num : (0:ℝ) < 1/3)
        (by norm_num)).ne (congrArg abs (he1.trans he0.symm))
    · exact (h.first_strict hf hC hp hz he hlt ht.2).false
  exact fun r hr => abs_nonpos_iff.mp ((hC r hr).trans hn)

/-- The sole surviving first-pair low modes are translations. -/
theorem Profile.translation_kernel (h : Profile w) (hf : Continuous f)
    (he : ∀ r ∈ Ioc (0:ℝ) 2,
      outerMode w (fun s => innerMode w f 1 s - f s) 1 r - innerMode w f 1 r = -f r) :
    ∀ r ∈ Icc (0:ℝ) 2, f r = f 2 := by
  let g := fun s => f s - f 2
  have hg : Continuous g := hf.sub continuous_const
  have he' : ∀ r ∈ Ioc (0:ℝ) 2,
      outerMode w (fun s => innerMode w g 1 s - g s) 1 r - innerMode w g 1 r = -g r := by
    intro r hr
    have ho : outerMode w (fun s => innerMode w g 1 s - g s) 1 r =
        outerMode w (fun s => innerMode w f 1 s - f s) 1 r := by
      unfold outerMode
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hr.2] at hs
      dsimp only [g]
      rw [h.inner_shift hf _ (hr.1.trans_le hs.1),sub_sub_sub_cancel_right]
    rw [ho]
    unfold g
    rw [h.inner_shift hf _ hr.1]
    linarith [he r hr]
  intro r hr
  exact sub_eq_zero.mp (h.first_zero_of_endpoint hg (sub_self _) he' r hr)

end Dust.Clock
