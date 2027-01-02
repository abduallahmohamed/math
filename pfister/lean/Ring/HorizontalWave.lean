import Ring.CenterLift

noncomputable section
open Real Dust.Clock Dust.Finite Set
namespace Dust.Spectral
variable {a : ℝ}

theorem horizontal_wave (h : 1 < a) : waveMap h 0 (horizontal h) = horizontal h := by
  apply vectorValue_ext
  intro x hx
  suffices he : asC (vectorValue h (waveMap h 0 (horizontal h)) x) =
      asC (vectorValue h (horizontal h) x) by
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    exact Prod.ext hr hi
  rw [waveMap_apply,wave_read h 0 _ hx,horizontal_apply h hx]
  simp_rw [fun θ => horizontal_apply h (diskTurn_inside θ hx)]
  simp only [neg_zero,zpow_zero,one_mul,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity)) _

end Dust.Spectral
