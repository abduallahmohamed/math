import Ring.ShellMean

noncomputable section
open Complex
namespace Dust.Clock

lemma wave_deriv (k : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => circleMap 0 1 t ^ k)
      (I * k * circleMap 0 1 θ ^ k) θ := by
  have hz : circleMap 0 1 θ ≠ 0 := by simp
  have hd := (hasDerivAt_zpow k _ (Or.inl hz)).comp θ (hasDerivAt_circleMap 0 1 θ)
  convert hd using 1
  · rfl
  simp only [zpow_sub₀ hz,zpow_one]
  field_simp

theorem wave_accel (k : ℤ) (θ : ℝ) :
    deriv (deriv (fun t : ℝ => circleMap 0 1 t ^ k)) θ =
      -((k:ℂ)^2) * circleMap 0 1 θ ^ k := by
  rw [show deriv (fun t : ℝ => circleMap 0 1 t ^ k) =
      fun t => I*k*circleMap 0 1 t ^ k from funext fun t => (wave_deriv k t).deriv]
  rw [((wave_deriv k θ).const_mul (I*k)).deriv]
  rw [← mul_assoc,← sq,mul_pow,I_sq]
  ring

/-- The value and the angular derivative at zero separate the two coefficients. -/
theorem split_waves {a b : ℂ} {j k : ℤ} (hne : j ≠ k)
    (he : ∀ θ : ℝ, a * circleMap 0 1 θ ^ j + b * circleMap 0 1 θ ^ k = 0) :
    a = 0 ∧ b = 0 := by
  have hv : a+b=0 := by simpa [circleMap] using he 0
  have hd := ((wave_deriv j 0).const_mul a).add ((wave_deriv k 0).const_mul b)
  have ho := hd.unique (show HasDerivAt (fun θ : ℝ =>
      a * circleMap 0 1 θ ^ j + b * circleMap 0 1 θ ^ k) 0 0 by
    rw [funext he]
    exact hasDerivAt_const _ _)
  simp [circleMap] at ho
  have hb := eq_neg_of_add_eq_zero_right hv
  rw [hb] at ho
  have hc : (j:ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show a * (I * ((j:ℂ)-k)) = 0 by
      rw [← ho]; ring)).resolve_right (mul_ne_zero I_ne_zero hc)
  exact ⟨ha,by simp [hb,ha]⟩
end Dust.Clock
#print axioms Dust.Clock.wave_deriv
#print axioms Dust.Clock.wave_accel
#print axioms Dust.Clock.split_waves
