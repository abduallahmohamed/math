import Ring.AugmentedKernel

noncomputable section
open Real Dust.Clock Dust.Finite Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {h : 1 < a}

lemma wave_eq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hp : Function.Periodic f (2*π)) (hq : Function.Periodic g (2*π))
    (he : ∀ k, waveAvg k f = waveAvg k g) : f = g := by
  have hn : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hz (k : ℤ) : (∫ θ in (0:ℝ)..2*π, circleMap 0 1 θ ^ (-k) * (f θ - g θ)) = 0 := by
    have hw := (continuous_circleMap 0 1).zpow₀ (-k) (fun _ => Or.inl (by simp))
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (f := fun x => circleMap 0 1 x ^ (-k) * f x) (g := fun x => circleMap 0 1 x ^ (-k) * g x) ((hw.mul hf).intervalIntegrable _ _)
      ((hw.mul hg).intervalIntegrable _ _)]
    exact sub_eq_zero.mpr (mul_left_cancel₀ (inv_ne_zero hn) (he k))
  exact funext fun θ => sub_eq_zero.mp (wave_unique (hf.sub hg) (hp.sub hq) hz θ)

lemma periodic_deriv {f : ℝ → ℂ} (hp : Function.Periodic f (2*π)) :
    Function.Periodic (deriv f) (2*π) := by
  intro θ
  rw [← deriv_comp_add_const, show (fun t => f (t+2*π)) = f from funext hp]

lemma recover_laps {V W : DiskVector h} (hv : SymLap h V) (hw : SymLap h W)
    (hc : SmoothLaps h V) (hd : SmoothLaps h W)
    (he : ∀ k : ℤ, waveDisk h k W = (-((k:ℝ)^2)) • waveDisk h k V)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) :
    deriv (deriv (lapValue h V r)) = lapValue h W r := by
  have hf : ContDiff ℝ 1 (deriv (lapValue h V r)) :=
    (contDiff_succ_iff_deriv.mp (hc r hr)).2.2
  apply wave_eq (hf.continuous_deriv le_rfl) (hd r hr).continuous
    (periodic_deriv (periodic_deriv (lap_periodic h V r))) (lap_periodic h W r)
  intro k
  rw [waveAvg_accel k _ (lap_periodic h V r) (hc r hr),lap_average hv k hr,
    lap_average hw k hr,he]
  simp [amplitude,vectorValue,diskValue]

end Dust.Spectral
