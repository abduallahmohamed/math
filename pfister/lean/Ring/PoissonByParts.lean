import Ring.NewtonExpansion
import Ring.GaugeSmooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory
open scoped ContDiff
namespace Dust.Spectral

/-- Move one Cartesian derivative onto the compactly supported test function. -/
theorem poisson_by_parts {u φ : Space → ℝ} (hu : ContDiff ℝ ∞ u)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (k : Fin 3) :
    (∫ x, partialD k.succ (partialD k.succ u) x * φ x) =
      -(∫ x, partialD k.succ u x * partialD k.succ φ x) := by
  have h := smooth_stationary_partial hu k.succ
  have h₁ : Integrable (fun x => partialD k.succ (partialD k.succ u) x * φ x) :=
    ((smooth_stationary_partial h k.succ).continuous.mul hd.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have h₂ : Integrable (fun x => partialD k.succ u x * partialD k.succ φ x) :=
    (h.continuous.mul (smooth_stationary_partial hd k.succ).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (axisStep k)).mul_left
  have h₃ : Integrable (fun x => partialD k.succ u x * φ x) :=
    (h.continuous.mul hd.continuous).integrable_of_hasCompactSupport hc.mul_left
  have byParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := partialD k.succ u) (g := φ) (v := axisStep k) h₁ h₂ h₃ (fun x _ => h.differentiable (by simp) x)
      (fun x _ => hd.differentiable (by simp) x)
  have hneg := (congrArg Neg.neg byParts).symm
  rw [neg_neg] at hneg
  exact hneg

/-- A continuous residual vanishing against every smooth test vanishes pointwise. -/
theorem poisson_test_zero {u : Space → ℝ} (hu : Continuous u)
    (hz : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∫ x, u x * φ x) = 0) :
    ∀ x, u x = 0 := by
  have h : u =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hu.locallyIntegrable
    intro φ hd hc
    simpa only [smul_eq_mul, mul_comm] using hz φ hd hc
  exact congrFun (Measure.eq_of_ae_eq h hu continuous_const)

end Dust.Spectral
