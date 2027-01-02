import Ring.WaveAverage
import Ring.SplitWaves

open Real
namespace Dust.Clock

lemma waveAvg_deriv (k : ℤ) (f : ℝ → ℂ) (hp : Function.Periodic f (2*π))
    (hc : ContDiff ℝ 1 f) :
    waveAvg k (deriv f) = Complex.I * k * waveAvg k f := by
  let u := fun θ : ℝ => circleMap 0 1 θ ^ (-k)
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun θ => (wave_deriv (-k) θ).continuousAt
  let c : ℂ := Complex.I * ((-k:ℤ):ℂ)
  have hd : Continuous (fun θ => c * u θ) := continuous_const.mul hu
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 2*π) (u' := fun θ => c * u θ) hu.continuousOn hc.continuous.continuousOn
    (fun θ _ => wave_deriv (-k) θ) (fun θ _ => (hc.differentiable one_ne_zero θ).hasDerivAt)
    (hd.intervalIntegrable _ _) ((hc.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hb : u (2*π)*f (2*π) = u 0*f 0 := by simpa only [zero_add] using wave_period k f hp 0
  rw [hb,sub_self,zero_sub] at he
  simp_rw [mul_assoc c] at he
  rw [intervalIntegral.integral_const_mul] at he
  change ((2*π:ℝ):ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*π, u θ * deriv f θ) =
    Complex.I * k * (((2*π:ℝ):ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*π, u θ * f θ))
  rw [he]
  unfold c
  push_cast
  ring

theorem waveAvg_accel (k : ℤ) (f : ℝ → ℂ) (hp : Function.Periodic f (2*π))
    (hc : ContDiff ℝ 2 f) :
    waveAvg k (deriv (deriv f)) = -((k:ℂ)^2) * waveAvg k f := by
  have hp' : Function.Periodic (deriv f) (2*π) := by
    intro x
    rw [← deriv_comp_add_const,show (fun t => f (t+2*π)) = f from funext hp]
  have hc' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hc).2.2
  rw [waveAvg_deriv k (deriv f) hp' hc',waveAvg_deriv k f hp (hc.of_le (by norm_num)),
    ← mul_assoc,← sq,mul_pow,Complex.I_sq]
  ring

end Dust.Clock
