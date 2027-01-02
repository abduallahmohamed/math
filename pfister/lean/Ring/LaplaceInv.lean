import Mathlib.Analysis.Distribution.Sobolev

noncomputable section
open FourierTransform TemperedDistribution
open scoped SchwartzMap Real Laplacian
namespace Dust.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem multiplier_sub {a b : E → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth) (f : 𝓢'(E, ℂ)) :
    fourierMultiplierCLM ℂ (a - b) f =
      fourierMultiplierCLM ℂ a f - fourierMultiplierCLM ℂ b f := by
  simp only [fourierMultiplierCLM_apply, smulLeftCLM_sub ha hb, sub_apply,
    fourierInv_sub]

theorem bessel_laplacian (f : 𝓢'(E, ℂ)) :
    besselPotential E ℂ (-2) (Δ f) =
      (2 * π)^2 • (besselPotential E ℂ (-2) f - f) := by
  have h : (fun x : E ↦ Complex.ofReal (‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ))) =
      (fun _ : E ↦ (1 : ℂ)) - (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-2 / 2 : ℝ))) := by
    ext1 x
    simp only [Pi.sub_apply, show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_cast
    have ha : 0 < 1 + ‖x‖ ^ 2 := by positivity
    field_simp
    ring
  rw [besselPotential_neg_two_laplacian_eq, h, multiplier_sub (by fun_prop) (by fun_prop),
      fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply,
      neg_smul, ← smul_neg, neg_sub]
  rfl

end Dust.Spectral
#print axioms Dust.Spectral.bessel_laplacian
