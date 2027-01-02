import Ring.SpaceTest
import Ring.SpatialTestEval
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {x : Coeff} {F : Space → ℝ} {φ : Domain → ℝ}

theorem real_eval (hx : x =ᵐ[volume] fun p : Domain => (F p.ofLp : ℂ))
    (hk : HasCompactSupport φ) (hd : ContDiff ℝ ∞ φ) :
    represent 0 x (realTest φ hk hd) = ((∫ y, F y * spaceTest φ y : ℝ) : ℂ) := by
  rw [test_eval,← spaceTest_integral (fun y => F y * spaceTest φ y),← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hx] with p hp
  rw [hp,Complex.ofReal_mul]
  rfl

theorem real_deriv (hx : x =ᵐ[volume] fun p : Domain => (F p.ofLp : ℂ))
    (hk : HasCompactSupport φ) (hd : ContDiff ℝ ∞ φ) (i : Fin 3) :
    D i (represent 0 x) (realTest φ hk hd) =
      -((∫ y, F y * partialD i.succ (spaceTest φ) y : ℝ) : ℂ) := by
  rw [test_deriv,← spaceTest_integral (fun y => F y * partialD i.succ (spaceTest φ) y),
    ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards [hx] with p hp
  rw [hp,Complex.ofReal_mul,spaceTest_partial φ hd]

end Dust.Spectral.Spatial
