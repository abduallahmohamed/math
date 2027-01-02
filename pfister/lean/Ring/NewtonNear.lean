import Ring.NewtonSplit
import Ring.ShiftDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

lemma nearPart_measurable (mk : Measurable K) (mb : Measurable b) (x : Space) :
    Measurable (nearPart K b x) := by
  have hr := radial_cont.measurable
  unfold nearPart
  exact Measurable.ite (measurableSet_lt hr (hr.comp (measurable_const.sub measurable_id)))
    (mk.mul (mb.comp (measurable_const.sub measurable_id))) measurable_const

theorem nearPart_limit (hn : n ≤ 2) (hc : 0 ≤ C) (mk : Measurable K) (mb : Measurable b)
    (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n) (hb : ∀ y, |b y| ≤ C * massWeight y) :
    Tendsto (fun x => radial x ^ n * (∫ z, nearPart K b x z))
      (comap radial atTop) (𝓝 0) := by
  let F := fun x z => radial x ^ n * nearPart K b x z
  have hi := (nearWeight_integrable hn).const_mul (2^n * C)
  have hlim (z : Space) : Tendsto (fun x => F x z) (comap radial atTop) (𝓝 0) := by
    have ht := (shifted_weight_zero hn z).const_mul (|K z| * C)
    rw [mul_zero] at ht
    apply squeeze_zero_norm' _ ht
    filter_upwards with x
    have hx := radius_nn x
    have hw := massWeight_nn (x-z)
    unfold F nearPart
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx n)]
    split_ifs
    · rw [abs_mul]
      calc
        _ ≤ radial x ^ n * (|K z| * (C * massWeight (x-z))) := by gcongr; apply hb
        _ = _ := by ring
    · rw [abs_zero,mul_zero]; positivity
  have ht : Tendsto (fun x => ∫ z, F x z) (comap radial atTop) (𝓝 (∫ _z : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (f:=fun _ => 0) _
      (Eventually.of_forall fun x =>
        (measurable_const.mul (nearPart_measurable mk mb x)).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun z => ?_) hi
      (Eventually.of_forall hlim)
    have hx := radius_nn x
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx n)]
    apply le_trans _ (nearPart_bound hn hc hk hb x z)
    gcongr
    linarith
  simpa only [F,integral_const_mul,integral_zero] using ht
end Dust.Spectral
