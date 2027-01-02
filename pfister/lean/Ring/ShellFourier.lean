import Ring.SpatialAlgebra

noncomputable section
open FourierTransform MeasureTheory
namespace Dust.Spectral.Spatial

theorem shell_inverse (c : ℝ) (hc : 0 < c) (a : Domain → ℂ) (p : Domain) :
    𝓕⁻ (fun y : Domain => (c⁻¹ ^ 3 : ℝ) • a (c⁻¹ • y)) p = 𝓕⁻ a (c • p) := by
  have hd : Module.finrank ℝ Domain = 3 := by simp [Domain]
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp_rw [Circle.smul_def, smul_comm _ (c⁻¹ ^ 3 : ℝ), integral_smul, inv_pow]
  have he (f : Domain → ℂ) := Measure.integral_comp_smul_of_nonneg volume f c (hR := hc.le)
  simp only [hd] at he
  refine (he _).symm.trans ?_
  simp only [inv_smul_smul₀ hc.ne', real_inner_smul_left, real_inner_smul_right]

end Dust.Spectral.Spatial
