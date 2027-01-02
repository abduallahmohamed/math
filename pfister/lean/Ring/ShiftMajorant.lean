import Ring.NewtonAsymptotic

open MeasureTheory
namespace Dust.Spectral

private lemma weight_translate (x u z : Space) (hu : radial u ≤ 1) :
    massWeight (x + u - z) ≤ 16 * massWeight (x - z) := by
  have hx := radius_nn (x-z)
  have hy := radius_nn (x+u-z)
  have ht := (le_abs_self _).trans (radial_abs_sub (x+u-z) u)
  rw [show x+u-z-u = x-z by abel] at ht
  have hr : (1 + radial (x+u-z))⁻¹ ≤ 2 * (1 + radial (x-z))⁻¹ := by
    field_simp
    linarith
  unfold massWeight
  simpa only [mul_pow,show (2:ℝ)^4 = 16 by norm_num] using
    pow_le_pow_left₀ (by positivity) hr 4

/-- One integrable function controls the translated gradient integrand
throughout the unit ball of displacements. -/
theorem shift_majorant {b : Space → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ y, |b y| ≤ C * massWeight y) (x : Space) :
    ∃ g : Space → ℝ, Integrable g ∧ ∀ u : Space, radial u ≤ 1 → ∀ z : Space,
      (radial z)⁻¹ ^ 2 * |b (x + u - z)| ≤ g z := by
  have hm : Measurable massWeight :=
    ((measurable_const.add radial_cont.measurable).inv.pow_const (4:ℕ))
  have hs : 0 ≤ 16*C := by positivity
  have hi := newton_finite (n:=2) (K:=fun z => (radial z)⁻¹ ^ 2)
    (b:=fun y => 16*C * massWeight y) le_rfl hs
    (radial_cont.measurable.inv.pow_const (2:ℕ)) (measurable_const.mul hm)
    (fun z => (abs_of_nonneg (sq_nonneg _)).le)
    (fun y => (abs_of_nonneg (mul_nonneg hs (massWeight_nn y))).le) x
  refine ⟨_, (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hi, ?_⟩
  intro u hu z
  simp only [Function.comp_apply,sub_sub_cancel]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (hb _).trans
  exact (mul_le_mul_of_nonneg_left (weight_translate x u z hu) hc).trans_eq (by ring)

end Dust.Spectral
