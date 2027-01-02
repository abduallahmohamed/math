import Ring.FullKernel

noncomputable section
open Dust.Finite Dust.Clock Set Real
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 800000

def SpinMotion (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) (t : ℝ) :=
  let h : 1 < a := by linarith
  ∀ r ∈ Ioc (0:ℝ) 2, ∀ θ : ℝ,
    (p normalizedWeight r:ℂ) * deriv (deriv (lapValue h V r)) θ +
      sampleMap h (turnXY θ (r,0)) (gravityLinear ha hn V) = t

lemma avg_spin (f : ℝ → ℂ) (hp : Function.Periodic f (2*π)) (hc : ContDiff ℝ 2 f)
    (t c : ℂ) : waveAvg 0 (fun θ => t - c * deriv (deriv f) θ) = t := by
  have hd : Continuous (fun θ => c * deriv (deriv f) θ) :=
    continuous_const.mul ((show ContDiff ℝ 1 (deriv f) from (contDiff_succ_iff_deriv.mp hc).2.2).continuous_deriv le_rfl)
  have he := avg_mul 0 c (deriv (deriv f))
  rw [waveAvg_accel 0 f hp hc] at he
  simp only [waveAvg,neg_zero,zpow_zero,one_mul,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,zero_mul,mul_zero] at he
  simp only [waveAvg,neg_zero,zpow_zero,one_mul]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,Complex.real_smul,mul_sub,he,sub_zero,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

theorem spin_projection (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) (t : ℝ) :
    let h : 1 < a := by linarith
    SymLap h V → SmoothLaps h V → SpinMotion ha hn V t →
    let g := amplitude h (waveDisk h 2 V)
    ∀ r ∈ Ioc (0:ℝ) 2, p normalizedWeight r * (outerMode normalizedWeight g 1 r - g r) = t := by
  intro h hs hc he g r hr
  let Y := waveDisk h 2 V
  have hy : PureMode h Y (1+(↑(1:ℕ):ℤ)) := by norm_num; exact wave_pure hs 2
  obtain ⟨_,hl⟩ := vector_lip ha Y
  have hg := normalizedWeight_spec.1.gravity_high (amplitude_cont ha Y) 1 hy hl hr
  have ht : gravityLap ha hn V r =
      fun θ => (t:ℂ) - (p normalizedWeight r:ℂ)*deriv (deriv (lapValue h V r)) θ := by
    funext θ
    exact eq_sub_of_add_eq' (he r hr θ)
  apply Complex.ofReal_injective
  exact hg.symm.trans ((gravity_integral ha hn Y hr).symm.trans
    ((gravity_average ha hn 2 V hr).trans (by
      rw [ht,sub_self,avg_spin _ (lap_periodic h V r) (hc r hr)])))

end Dust.Spectral
