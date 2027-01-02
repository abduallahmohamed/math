import Ring.ModeTurn

noncomputable section
open Real
open scoped ComplexConjugate
namespace Dust.Clock

def waveAvg (k : ℤ) (f : ℝ → ℂ) : ℂ :=
  ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, circleMap 0 1 θ ^ (-k) * f θ)

lemma wave_period (k : ℤ) (f : ℝ → ℂ) (hp : Function.Periodic f (2*π)) :
    Function.Periodic (fun θ => circleMap 0 1 θ ^ (-k) * f θ) (2*π) := by
  intro θ
  dsimp only
  rw [periodic_circleMap 0 1 θ,hp θ]

theorem waveAvg_shift (k : ℤ) (f : ℝ → ℂ) (hp : Function.Periodic f (2*π)) (φ : ℝ) :
    waveAvg k (fun θ => f (θ+φ)) = waveAvg k f * circleMap 0 1 φ ^ k := by
  let g := fun θ => circleMap 0 1 θ ^ (-k) * f θ
  have hg : Function.Periodic g (2*π) := wave_period k f hp
  have he : (fun θ => circleMap 0 1 θ ^ (-k) * f (θ+φ)) =
      fun θ => g (θ+φ) * circleMap 0 1 φ ^ k := by
    funext θ
    have hne : circleMap 0 1 φ ^ k ≠ 0 := zpow_ne_zero k (by simp)
    unfold g
    rw [unit_add,mul_zpow,zpow_neg (circleMap 0 1 φ)]
    field_simp
  unfold waveAvg
  rw [he,intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_add_right g,
    zero_add,add_comm (2*π) φ,hg.intervalIntegral_add_eq φ 0,zero_add,mul_assoc]

theorem waveAvg_real (k : ℤ) (f : ℝ → ℂ) (hp : Function.Periodic f (2*π))
    (hs : ∀ θ, f (-θ) = conj (f θ)) : (waveAvg k f).im = 0 := by
  let g := fun θ => circleMap 0 1 θ ^ (-k) * f θ
  have hg : Function.Periodic g (2*π) := wave_period k f hp
  have he : (fun θ => conj (g θ)) = fun θ => g (-θ) := by
    funext θ
    simp only [g,map_mul,map_zpow₀,conj_circleMap_zero,hs]
  have hi : conj (∫ θ in (0:ℝ)..2*π, g θ) = ∫ θ in (0:ℝ)..2*π, g θ := by
    have ht : (∫ θ in (0:ℝ)..2*π, g (-θ)) = ∫ θ in (0:ℝ)..2*π, g θ := by
      rw [intervalIntegral.integral_comp_neg g,neg_zero]
      simpa only [neg_add_cancel,zero_add] using hg.intervalIntegral_add_eq (-(2*π)) 0
    refine Eq.trans ?_ ht
    rw [← he]
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
      intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),integral_conj]
  have hr : conj (waveAvg k f) = waveAvg k f := by
    change conj (((2*π:ℝ):ℂ)⁻¹ * ∫ θ in (0:ℝ)..2*π, g θ) = _
    rw [map_mul,map_inv₀,Complex.conj_ofReal,hi]
    rfl
  have hh := congrArg Complex.im hr
  rw [Complex.conj_im] at hh
  linarith

end Dust.Clock
#print axioms Dust.Clock.waveAvg_shift
#print axioms Dust.Clock.waveAvg_real
