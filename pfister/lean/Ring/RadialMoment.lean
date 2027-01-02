import Ring.CoreProfile
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open MeasureTheory Set
namespace Dust.Clock
variable {w f : ℝ → ℝ} {r : ℝ}

def moment (w f : ℝ → ℝ) (n : ℕ) (r : ℝ) :=
  (n:ℝ) * (∫ s in (0:ℝ)..r, q w s * s^n * f s) / (r^n)^2

def innerMode (w f : ℝ → ℝ) (n : ℕ) (r : ℝ) :=
  r^n * moment w f n r / (r * p w r)

lemma Profile.moment_deriv (h : Profile w) (hf : Continuous f) (n : ℕ) (hr : 0 < r) :
    HasDerivAt (moment w f n)
      (((n:ℝ)*q w r*f r - 2*n*p w r*innerMode w f n r) / r^n) r := by
  have hc : Continuous (fun s => q w s * s^n * f s) :=
    ((continuous_const.mul h.cont).mul (continuous_id.pow n)).mul hf
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd : HasDerivAt (fun s : ℝ => s^n) ((n:ℝ)*r^n/r) r := by
    convert hasDerivAt_pow n r using 1
    cases n with
    | zero => simp
    | succ k => simp [pow_succ]; field_simp
  have hp := h.p_pos hr
  convert (hi.const_mul (n:ℝ)).div (hd.pow 2) (by simp only [Pi.pow_apply]; positivity) using 1
  · rfl
  simp only [innerMode,moment,Pi.pow_apply]
  field_simp
  ring

lemma Profile.radial_cont (h : Profile w) (hr : 0 < r) : ContinuousAt (p w) r := by
  apply ContinuousAt.congr ((h.mass_deriv r).continuousAt.div
    (continuousAt_id.pow 2) (by change r^2 ≠ 0; positivity))
  filter_upwards [lt_mem_nhds hr] with s hs
  simp [p,ne_of_gt hs]

lemma Profile.inner_cont (h : Profile w) (hf : Continuous f) (n : ℕ) (hr : 0 < r) :
    ContinuousAt (innerMode w f n) r := by
  exact ((continuousAt_id.pow n).mul (h.moment_deriv hf n hr).continuousAt).div
    (continuousAt_id.mul (h.radial_cont hr)) (mul_ne_zero hr.ne' (h.p_pos hr).ne')

def outerMode (w g : ℝ → ℝ) (n : ℕ) (r : ℝ) :=
  r^n / (r * p w r) * (∫ s in r..2, (n:ℝ)*q w s*g s/s^n)

theorem Profile.pair_identity (h : Profile w) (hf : Continuous f) (n : ℕ)
    (hr : 0 < r) (hr2 : r ≤ 2) :
    outerMode w (fun s => innerMode w f n s - f s) n r - innerMode w f n r =
      r^n / (r*p w r) * ((∫ s in r..2, (n:ℝ)*(q w s-2*p w s)*innerMode w f n s/s^n)
        - moment w f n 2) := by
  let a := fun s => (n:ℝ)*q w s*(innerMode w f n s - f s)/s^n
  let b := fun s => (n:ℝ)*(q w s-2*p w s)*innerMode w f n s/s^n
  have hs : ∀ s ∈ uIcc r 2, 0 < s := by
    rw [uIcc_of_le hr2]
    exact fun _ ht => hr.trans_le ht.1
  have hc : Continuous (q w) := continuous_const.mul h.cont
  have ha : IntervalIntegrable a volume r 2 := by
    apply ContinuousOn.intervalIntegrable
    intro s ht
    exact (((continuousAt_const.mul hc.continuousAt).mul
      ((h.inner_cont hf n (hs s ht)).sub hf.continuousAt)).div
        (continuousAt_id.pow n) (pow_ne_zero _ (hs s ht).ne')).continuousWithinAt
  have hb : IntervalIntegrable b volume r 2 := by
    apply ContinuousOn.intervalIntegrable
    intro s ht
    have hp := h.radial_cont (hs s ht)
    exact (((continuousAt_const.mul (hc.continuousAt.sub (continuousAt_const.mul hp))).mul
      (h.inner_cont hf n (hs s ht))).div
        (continuousAt_id.pow n) (pow_ne_zero _ (hs s ht).ne')).continuousWithinAt
  have hd : ∀ s ∈ uIcc r 2, HasDerivAt (moment w f n) (b s - a s) s := by
    intro s ht
    convert h.moment_deriv hf n (hs s ht) using 1
    dsimp [b,a]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hb.sub ha)
  rw [intervalIntegral.integral_sub hb ha] at he
  change r^n / (r*p w r) * (∫ s in r..2, a s) - _ =
    _ * ((∫ s in r..2, b s) - _)
  rw [show (∫ s in r..2, a s) = (∫ s in r..2, b s) - (moment w f n 2 - moment w f n r) by linarith]
  unfold innerMode
  ring

lemma Profile.inner_translation (h : Profile w) (hr : 0 < r) :
    innerMode w (fun _ => 1) 1 r = 1 := by
  have hp := h.mass_pos hr
  simp only [innerMode,moment,q,p,ite_eq_right hr.ne',pow_one,mul_one,Nat.cast_one,one_mul]
  simp_rw [mul_assoc (2*Real.pi)]
  rw [intervalIntegral.integral_const_mul]
  unfold mass at *
  have hn := right_ne_zero_of_mul hp.ne'
  field_simp

theorem Profile.pair_core (h : Profile w) (hf : Continuous f) (n : ℕ) :
    ∃ c : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1/3 →
    outerMode w (fun s => innerMode w f n s - f s) n r - innerMode w f n r =
      r^n / r * c := by
  let b := fun s => (n:ℝ)*(q w s-2*p w s)*innerMode w f n s/s^n
  refine ⟨((∫ s in (1/3:ℝ)..2, b s) - moment w f n 2) / (Real.pi*w 0), ?_⟩
  intro r hr hs
  have he : (∫ s in r..2, b s) = ∫ s in (1/3:ℝ)..2, b s := by
    rw [intervalIntegral.integral_of_le (by linarith : r ≤ 2),
      intervalIntegral.integral_of_le (by norm_num : (1/3:ℝ) ≤ 2)]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hm : s ≤ 1/3
    · by_cases hl : r < s
      · have ht : 0 ≤ s := hr.le.trans hl.le
        have hz : b s = 0 := by
          unfold b q
          rw [h.p_core ht hm,h.core s ⟨ht,hm⟩]
          ring
        simp [indicator,hz]
      · simp only [indicator, mem_Ioc, hl, not_lt.mpr hm, false_and, ite_false]
    · have ht := lt_of_not_ge hm
      simp only [indicator,mem_Ioc,ht,hs.trans_lt ht]
  rw [h.pair_identity hf n hr (by linarith),h.p_core hr.le hs]
  change _ * ((∫ s in r..2, b s) - _) = _
  rw [he]
  ring

end Dust.Clock
