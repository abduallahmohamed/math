import Ring.SobolevCoords
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open scoped ContDiff
namespace Dust.Spectral

def divide (A : Coeff →L[ℝ] Coeff) (b : Coeff) :=
  ContinuousLinearMap.inverse (ContinuousLinearMap.id ℝ Coeff + A) b

theorem divide_spec {A : Coeff →L[ℝ] Coeff} (ha : ‖A‖ < 1) (b : Coeff) :
    divide A b + A (divide A b) = b := by
  have hu : IsUnit (1 + A) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (show ‖-A‖ < 1 by simpa)
  have h := Ring.mul_inverse_cancel _ hu
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at h
  exact DFunLike.congr_fun h b

theorem divide_smooth_at {A : Coeff →L[ℝ] Coeff} (ha : ‖A‖ < 1) (b : Coeff) :
    ContDiffAt ℝ ∞ (fun p : (Coeff →L[ℝ] Coeff) × Coeff => divide p.1 p.2) (A,b) := by
  let f := fun p : (Coeff →L[ℝ] Coeff) × Coeff => ContinuousLinearMap.id ℝ Coeff + p.1
  have hu : IsUnit (1 + A) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (show ‖-A‖ < 1 by simpa)
  have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (f (A,b)) := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    exact contDiffAt_ringInverse ℝ hu.unit
  have hf : ContDiff ℝ ∞ f := contDiff_const.add contDiff_fst
  exact (h.comp _ hf.contDiffAt).clm_apply contDiff_snd.contDiffAt

theorem divide_smooth :
    ContDiffAt ℝ ∞ (fun p : (Coeff →L[ℝ] Coeff) × Coeff => divide p.1 p.2) (0,0) :=
  divide_smooth_at (by simp) 0

end Dust.Spectral
#print axioms Dust.Spectral.divide_spec
#print axioms Dust.Spectral.divide_smooth
#print axioms Dust.Spectral.divide_smooth_at
