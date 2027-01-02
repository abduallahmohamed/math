import Ring.RadialMoment

noncomputable section
open MeasureTheory Set Real
namespace Dust.Clock
variable {w f : ℝ → ℝ} {r : ℝ}

lemma split_shell {a b g : ℝ → ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    (ha : IntervalIntegrable a volume 0 r) (hb : IntervalIntegrable b volume r 2)
    (h₁ : ∀ s ∈ Ioo 0 r, g s = a s) (h₂ : ∀ s ∈ Ioc r 2, g s = b s) :
    (∫ s in (0:ℝ)..2, g s) = (∫ s in (0:ℝ)..r, a s) + (∫ s in r..2, b s) := by
  have hl : g =ᵐ[volume.restrict (Ioc 0 r)] a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (Measure.ae_ne volume r)]
      with s hs hn
    exact h₁ s ⟨hs.1, hs.2.lt_of_ne hn⟩
  have hu : g =ᵐ[volume.restrict (Ioc r 2)] b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact h₂ s hs
  have hg : IntervalIntegrable g volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp ha).congr hl.symm)
  have hg' : IntervalIntegrable g volume r 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr2).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr2).mp hb).congr hu.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hg hg',
    intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr2,
    intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr2,
    integral_congr_ae hl,integral_congr_ae hu]

lemma shell_base (w f : ℝ → ℝ) (hr : 0 < r) :
    (∫ s in (0:ℝ)..r, q w s*s*(-f r/r^2)) = -p w r*f r := by
  unfold q
  simp_rw [mul_assoc (2*π) (w _)]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,p,ite_eq_right hr.ne']
  unfold mass
  ring

theorem Profile.low_integral (h : Profile w) (hf : Continuous f) (n : ℕ)
    (hr : 0 < r) (hr2 : r ≤ 2) :
    (∫ s in (0:ℝ)..2, if s < r then q w s*s*(-f r / r^2 + (n:ℝ)*s^n*f s/(s*r^(n+1)))
      else 0) = p w r*(innerMode w f n r - f r) := by
  have hc : Continuous (q w) := continuous_const.mul h.cont
  have ha : IntervalIntegrable (fun s => q w s*s*(-f r/r^2)) volume 0 r :=
    ((hc.mul continuous_id).mul (continuous_const (y := -f r/r^2))).intervalIntegrable (μ := volume) 0 r
  have hb : IntervalIntegrable (fun s => q w s*s^n*f s*((n:ℝ)/r^(n+1))) volume 0 r :=
    (((hc.mul (continuous_id.pow n)).mul hf).mul
      (continuous_const (y := (n:ℝ)/r^(n+1)))).intervalIntegrable (μ := volume) 0 r
  rw [split_shell hr hr2 (ha.add hb) (intervalIntegrable_const (c := (0:ℝ))) ?_ ?_]
  · rw [intervalIntegral.integral_add ha hb,shell_base w f hr,
      intervalIntegral.integral_mul_const,intervalIntegral.integral_zero,add_zero]
    have hp := h.p_pos hr
    unfold innerMode moment
    rw [pow_succ]
    field_simp
    ring
  · intro s hs
    rw [ite_eq_left hs.2]
    have hs' := hs.1
    field_simp
  · intro s hs
    simp [not_lt.mpr hs.1.le]

theorem Profile.high_integral (h : Profile w) (hf : Continuous f) (n : ℕ)
    (hr : 0 < r) (hr2 : r ≤ 2) :
    (∫ s in (0:ℝ)..2, if s < r then q w s*s*(-f r/r^2)
      else q w s*n*r^n*f s/(r*s^n)) = p w r*(outerMode w f n r - f r) := by
  have hc : Continuous (q w) := continuous_const.mul h.cont
  have ha : IntervalIntegrable (fun s => q w s*s*(-f r/r^2)) volume 0 r :=
    ((hc.mul continuous_id).mul (continuous_const (y := -f r/r^2))).intervalIntegrable (μ := volume) 0 r
  have hb : IntervalIntegrable (fun s => ((n:ℝ)*q w s*f s/s^n)*(r^n/r)) volume r 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr2]
    intro s hs
    exact ((((continuousAt_const.mul hc.continuousAt).mul hf.continuousAt).div
      (continuousAt_id.pow n) (pow_ne_zero _ (hr.trans_le hs.1).ne')).mul
        continuousAt_const).continuousWithinAt
  rw [split_shell hr hr2 ha hb ?_ ?_]
  · rw [shell_base w f hr,intervalIntegral.integral_mul_const]
    have hp := h.p_pos hr
    unfold outerMode
    field_simp
    ring
  · intro s hs
    simp [hs.2]
  · intro s hs
    rw [ite_eq_right (not_lt.mpr hs.1.le)]
    have hs' := hr.trans hs.1
    field_simp

end Dust.Clock
