import Ring.RadialMoment

noncomputable section
open MeasureTheory Set
namespace Dust.Clock
variable {w f : ℝ → ℝ} {r C : ℝ}
variable {n : ℕ}

theorem Profile.inner_bound (h : Profile w) (hC : ∀ s ∈ Icc 0 2, |f s| ≤ C)
    (hn : 1 ≤ n) (hr : 0 < r) (hr2 : r ≤ 2) :
    |innerMode w f n r| ≤ (n:ℝ)*C := by
  cases n with
  | zero => omega
  | succ k =>
    have hp := h.mass_pos hr
    have hc : Continuous (q w) := continuous_const.mul h.cont
    have hi : |∫ s in (0:ℝ)..r, q w s * s^(k+1) * f s| ≤
        ∫ s in (0:ℝ)..r, q w s * s * (r^k*C) := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le hr.le _
        (((hc.mul continuous_id).mul continuous_const).intervalIntegrable _ _)
      filter_upwards with s
      intro hs
      have hq : 0 ≤ q w s := mul_nonneg (by positivity) (h.nonneg hs.1.le)
      have hs0 := hs.1.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ q w s * s^(k+1)),
        pow_succ, show q w s * (s^k*s) * |f s| = q w s * s * (s^k * |f s|) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hs0 hs.2 k)
        (hC s ⟨hs0,hs.2.trans hr2⟩) (abs_nonneg _) (by positivity)) (by positivity)
    rw [intervalIntegral.integral_mul_const,
      show (∫ s in (0:ℝ)..r, q w s * s) = mass w r by
        unfold q mass
        simp_rw [mul_assoc (2*Real.pi)]
        rw [intervalIntegral.integral_const_mul]] at hi
    rw [innerMode, moment, p, ite_eq_right hr.ne', abs_div,
      abs_of_pos (by positivity : 0 < r*(mass w r / r^2)), abs_mul,
      abs_of_pos (by positivity : 0 < r^(k+1)), abs_div, abs_of_pos (by positivity :
        0 < (r^(k+1))^2), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ r^(k+1) * ((↑(k+1:ℕ) * (mass w r * (r^k*C))) / (r^(k+1))^2)
          / (r * (mass w r/r^2)) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp

theorem Profile.radial_deriv (h : Profile w) (hr : 0 < r) :
    HasDerivAt (p w) ((q w r - 2*p w r)/r) r := by
  have hd := (h.mass_deriv r).div (hasDerivAt_pow 2 r) (by change r^2 ≠ 0; positivity)
  convert hd.congr_of_eventuallyEq (f₁ := p w) _ using 1
  · rw [p,ite_eq_right hr.ne']
    norm_num
    field_simp
  · filter_upwards [lt_mem_nhds hr] with s hs
    simp [p,hs.ne']

theorem Profile.pair_bound (h : Profile w) (hf : Continuous f)
    (hC : ∀ s ∈ Icc 0 2, |f s| ≤ C) (hn : 1 ≤ n) (hr : 0 < r) (hr2 : r ≤ 2) :
    |outerMode w (fun s => innerMode w f n s - f s) n r - innerMode w f n r| ≤
      (n:ℝ)^2 * C := by
  cases n with
  | zero => omega
  | succ k =>
    let N := ((k+1 : ℕ):ℝ)
    let b := fun s => N*(q w s-2*p w s)*innerMode w f (k+1) s/s^(k+1)
    let d := fun s => (q w s-2*p w s)/s
    have hp := h.p_pos hr
    have hp2 := h.p_pos (show (0:ℝ) < 2 by norm_num)
    have hC0 := (abs_nonneg (f r)).trans (hC _ ⟨hr.le,hr2⟩)
    have hN : 1 ≤ N := by unfold N; exact_mod_cast hn
    have hN0 : 0 ≤ N := by linarith
    have hs : ∀ s ∈ uIcc r 2, 0 < s := by
      rw [uIcc_of_le hr2]
      exact fun _ ht => hr.trans_le ht.1
    have hd : IntervalIntegrable d volume r 2 := by
      apply ContinuousOn.intervalIntegrable
      intro s ht
      have hc : Continuous (q w) := continuous_const.mul h.cont
      exact ((hc.continuousAt.sub (continuousAt_const.mul (h.radial_cont (hs s ht)))).div
        continuousAt_id (hs s ht).ne').continuousWithinAt
    have he : (∫ s in r..2, d s) = p w 2 - p w r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s ht => h.radial_deriv (hs s ht)) hd
    have hi : |∫ s in r..2, r^k * b s| ≤ ∫ s in r..2, -d s * (N^2*C) := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le hr2 _ (hd.neg.mul_const _)
      filter_upwards with s
      intro ht
      have ht0 := hr.trans ht.1
      have hq : q w s - 2*p w s ≤ 0 :=
        sub_nonpos.mpr ((div_le_iff₀ (h.p_pos ht0)).mp (h.alpha_mem ht0).2)
      have hd0 : 0 ≤ -d s := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hq ht0.le)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hr _)]
      calc
        _ ≤ s^k * |b s| := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hr.le ht.1.le k) (abs_nonneg _)
        _ = -d s * (N * |innerMode w f (k+1) s|) := by
          unfold b d
          rw [abs_div, abs_of_pos (pow_pos ht0 _),abs_mul, abs_mul,
            abs_of_nonneg hN0,abs_of_nonpos hq,pow_succ]
          field_simp
        _ ≤ _ := by
          rw [sq,mul_assoc N N]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (h.inner_bound hC hn ht0 ht.2) hN0) hd0
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_neg,he] at hi
    have hj : |r^k * moment w f (k+1) 2| ≤ p w 2 * (N^2*C) := by
      rw [abs_mul,abs_of_pos (pow_pos hr _)]
      calc
        _ ≤ (2:ℝ)^k * |moment w f (k+1) 2| :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hr2 k) (abs_nonneg _)
        _ = p w 2 * |innerMode w f (k+1) 2| := by
          rw [innerMode,abs_div,abs_of_pos (by positivity : 0 < 2*p w 2),
            abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(k+1)),pow_succ]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ((h.inner_bound hC hn (by norm_num) le_rfl).trans
          (mul_le_mul_of_nonneg_right (by nlinarith : N ≤ N^2) hC0)) hp2.le
    rw [h.pair_identity hf _ hr hr2,pow_succ r,
      show r^k*r/(r*p w r) = r^k/p w r by field_simp,div_mul_eq_mul_div,
      abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_sub]
    apply (abs_sub _ _).trans
    change _ ≤ N^2*C*p w r
    linarith only [hi,hj]

/-- The reduced homogeneous pair has no nonzero low component above the
translation mode. The equation is only needed at positive radius. -/
theorem Profile.pair_kernel (h : Profile w) (hf : Continuous f) (hn : 2 ≤ n)
    (he : ∀ r ∈ Ioc (0:ℝ) 2,
      outerMode w (fun s => innerMode w f n s - f s) n r - innerMode w f n r =
        (n:ℝ)^2 * ((n:ℝ)^2 - 2) * f r) :
    ∀ r ∈ Icc (0:ℝ) 2, f r = 0 := by
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)) hf.abs.continuousOn
  have hC : ∀ r ∈ Icc (0:ℝ) 2, |f r| ≤ |f t| := fun _ hr => hmax hr
  let k := (n:ℝ)^2 * ((n:ℝ)^2 - 2)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk : (n:ℝ)^2 < k := by
    have ha : 4 ≤ (n:ℝ)^2 := by nlinarith
    unfold k
    nlinarith
  have hb : Ioc (0:ℝ) 2 ⊆ {r | k * |f r| ≤ (n:ℝ)^2 * |f t|} := by
    intro r hr
    have hi := h.pair_bound hf hC (by omega : 1 ≤ n) hr.1 hr.2
    rw [he r hr,abs_mul,abs_of_pos (lt_of_le_of_lt (sq_nonneg _) hk)] at hi
    exact hi
  have hc := closure_minimal hb (isClosed_le (continuous_const.mul hf.abs) continuous_const)
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 2)] at hc
  have hz : |f t| ≤ 0 := by
    by_contra! hp
    exact (mul_lt_mul_of_pos_right hk hp).not_ge (hc ht)
  exact fun r hr => abs_nonpos_iff.mp ((hC r hr).trans hz)

end Dust.Clock
