import Ring.ClockSpin
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

open Dust.Finite Real Set MeasureTheory
namespace Dust.Clock

theorem shell_polar {f : XY → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0:ℝ), (r:ℂ) *
      ∫ θ in (-π)..π, f (r * cos θ, r * sin θ) := by
  have hs := polarCoord.open_target.measurableSet
  have hi : IntegrableOn f (polarCoord.symm '' polarCoord.target) := hf.integrableOn
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn] at hi
  have ht : IntegrableOn (fun p => p.1 • f (polarCoord.symm p)) polarCoord.target := by
    apply hi.congr_fun _ hs
    intro p hp
    dsimp only
    rw [det_fderivPolarCoordSymm,abs_of_pos hp.1]
  rw [← integral_comp_polarCoord_symm f]
  refine (setIntegral_prod _ (μ := volume) (ν := volume) (s := Ioi 0)
    (t := Ioo (-π) π) ht).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), ← integral_const_mul]
  refine (setIntegral_congr_set Ioo_ae_eq_Ioc).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  exact Complex.real_smul

end Dust.Clock
#print axioms Dust.Clock.shell_polar
