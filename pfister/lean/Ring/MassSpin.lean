import Ring.TranslationMode

open Set MeasureTheory
namespace Dust.Clock

/-- In the zero angular component, a constant forcing must vanish.
The conserved product is mass times the difference between the outer integral and the forcing. -/
theorem Profile.spin_zero {w g : ℝ → ℝ} {t : ℝ} (h : Profile w) (hg : Continuous g)
    (he : ∀ r ∈ Ioc (0:ℝ) 2, p w r * (outerMode w g 1 r - g r) = t) : t = 0 := by
  let u := fun s => q w s * g s / s
  let H := fun r => ∫ s in r..(2:ℝ), u s
  let F := fun r => mass w r * (H r - t)
  have hu : ∀ s ∈ Ioi (0:ℝ), ContinuousAt u s := by
    intro s hs
    have hq : Continuous (q w) := continuous_const.mul h.cont
    exact ((hq.mul hg).continuousAt.div continuousAt_id (ne_of_gt hs))
  have hv (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) : H r - t = p w r * g r := by
    have hp := h.p_pos hr.1
    have hr' := hr.1
    have hd : p w r * outerMode w g 1 r = H r := by
      simp only [outerMode,H,u,pow_one,Nat.cast_one,one_mul]
      field_simp
    linarith [he r hr]
  have hf (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) : HasDerivAt F 0 r := by
    have hi : IntervalIntegrable u volume r 2 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2]
      exact fun s hs => (hu s (hr.1.trans_le hs.1)).continuousWithinAt
    have hh : HasDerivAt H (-u r) r :=
      intervalIntegral.integral_hasDerivAt_left hi
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hu r hr.1) (hu r hr.1)
    have hp := hr.1
    convert (h.mass_deriv r).mul (hh.sub_const t) using 1
    rw [hv r hr,p,ite_eq_right hp.ne']
    unfold u
    field_simp
    ring
  have hc (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) : F r = F 2 := by
    have hd : ∀ s ∈ uIcc r 2, HasDerivAt F 0 s := by
      rw [uIcc_of_le hr.2]
      exact fun s hs => hf s ⟨hr.1.trans_le hs.1,hs.2⟩
    have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const (c := 0))
    exact (sub_eq_zero.mp (by simpa using hj.symm : F 2 - F r = 0)).symm
  have hs : Ioc (0:ℝ) (1/3) ⊆ {r | mass w r * (Real.pi*w 0 * g r) = F 2} := by
    intro r hr
    have hr' : r ∈ Ioc (0:ℝ) 2 := ⟨hr.1, hr.2.trans (by norm_num)⟩
    have ht := hc r hr'
    unfold F at ht
    rw [hv r hr', h.p_core hr.1.le hr.2] at ht
    exact ht
  have hm : Continuous (mass w) := continuous_iff_continuousAt.mpr
    fun r => (h.mass_deriv r).continuousAt
  have hz := closure_minimal hs
    (isClosed_eq (hm.mul (continuous_const.mul hg)) continuous_const)
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1/3)] at hz
  have ht : mass w 0 * (Real.pi*w 0 * g 0) = F 2 := hz ⟨le_rfl,by norm_num⟩
  have h0 : mass w 0 = 0 := by simp [mass]
  have hp := h.mass_pos (show (0:ℝ) < 2 by norm_num)
  simpa [h0,F,H,hp.ne'] using ht

end Dust.Clock
