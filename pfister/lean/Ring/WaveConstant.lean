import Ring.WaveUnique
import Ring.WaveAverage
import Ring.FirstShell

open Real
namespace Dust.Clock

theorem wave_constant {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f (2*π))
    (hz : ∀ k : ℤ, k ≠ 0 → waveAvg k f = 0) : ∀ θ, f θ = waveAvg 0 f := by
  have hn : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let g := fun θ => f θ - waveAvg 0 f
  have hg : Function.Periodic g (2*π) := by
    intro θ
    simp only [g,hp θ]
  have hi (k : ℤ) : (∫ θ in (0:ℝ)..2*π, circleMap 0 1 θ ^ (-k) * g θ) = 0 := by
    have hw : Continuous (fun θ => circleMap 0 1 θ ^ (-k)) :=
      (continuous_circleMap 0 1).zpow₀ _ (fun _ => Or.inl (by simp))
    simp only [g,mul_sub]
    rw [intervalIntegral.integral_sub (f := fun θ => circleMap 0 1 θ ^ (-k) * f θ)
      (g := fun θ => circleMap 0 1 θ ^ (-k) * waveAvg 0 f) ((hw.mul hc).intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_mul_const]
    by_cases hk : k = 0
    · subst k
      simp only [neg_zero,zpow_zero,one_mul,intervalIntegral.integral_const,sub_zero,
        Complex.real_smul,waveAvg]
      rw [mul_one,mul_inv_cancel_left₀ hn,sub_self]
    have he : Function.Periodic (fun θ => circleMap 0 1 θ ^ (-k)) (2*π) := by
      intro θ
      simp only [periodic_circleMap 0 1 θ]
    have h0 := (mul_eq_zero.mp (hz k hk)).resolve_left (inv_ne_zero hn)
    have hv := he.intervalIntegral_add_eq 0 (-π)
    rw [zero_add,show -π + 2*π = π by ring,unit_zpow_mean (neg_ne_zero.mpr hk)] at hv
    rw [h0,hv,zero_mul,sub_zero]
  exact fun θ => sub_eq_zero.mp (wave_unique (hc.sub continuous_const) hg hi θ)

end Dust.Clock
#print axioms Dust.Clock.wave_constant
