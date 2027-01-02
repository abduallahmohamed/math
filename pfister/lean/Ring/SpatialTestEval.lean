import Ring.SpatialDistribution

noncomputable section
open LineDeriv TemperedDistribution MeasureTheory
open scoped ContDiff SchwartzMap
namespace Dust.Spectral.Spatial

theorem test_eval (x : Coeff) (φ : Domain → ℝ) (hs : HasCompactSupport φ)
    (hd : ContDiff ℝ ∞ φ) :
    represent 0 x (realTest φ hs hd) = ∫ p, x p * (φ p : ℂ) := by
  have h : represent 0 x = (x : Field) := (represented 0 x _).mpr (by simp)
  rw [h,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards with p
  exact mul_comm (φ p : ℂ) (x p)

theorem test_deriv (i : Fin 3) (x : Coeff) (φ : Domain → ℝ) (hs : HasCompactSupport φ)
    (hd : ContDiff ℝ ∞ φ) :
    D i (represent 0 x) (realTest φ hs hd) =
      -(∫ p, x p * (fderiv ℝ φ p (axes i) : ℂ)) := by
  have h : represent 0 x = (x : Field) := (represented 0 x _).mpr (by simp)
  rw [D,h,lineDerivOp_apply_apply,map_neg,Lp.toTemperedDistribution_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (Complex.ofRealCLM ∘ φ) p (axes i) * x p = _
  rw [fderiv_comp _ Complex.ofRealCLM.differentiableAt (hd.differentiable (by simp) p),
    Complex.ofRealCLM.fderiv,ContinuousLinearMap.comp_apply]
  exact mul_comm _ _

end Dust.Spectral.Spatial
