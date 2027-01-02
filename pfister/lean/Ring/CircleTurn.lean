import Ring.ShellAlgebra
import Ring.Cofactor

noncomputable section
open Dust.Finite MeasureTheory Real
namespace Dust.Clock

def turnXY (θ : ℝ) (x : XY) : XY :=
  (x.1*cos θ-x.2*sin θ,x.1*sin θ+x.2*cos θ)

def turnXYLinear (θ : ℝ) : XY →ₗ[ℝ] XY where
  toFun := turnXY θ
  map_add' := by intros; ext <;> simp [turnXY] <;> ring
  map_smul' := by intros; ext <;> simp [turnXY] <;> ring

lemma turnXY_lip (θ : ℝ) : ∃ K : NNReal, LipschitzWith K (turnXY θ) :=
  ⟨_,(turnXYLinear θ).toContinuousLinearMap.lipschitzWith⟩

lemma asC_turnXY (θ : ℝ) (x : XY) : asC (turnXY θ x) = circleMap 0 1 θ * asC x := by
  apply Complex.ext <;> simp [turnXY,asC,circleMap_zero_re,circleMap_zero_im] <;> ring

lemma rad_turnXY (θ : ℝ) (x : XY) : rad (turnXY θ x) = rad x := by
  rw [← asC_norm,asC_turnXY,norm_mul,norm_circleMap_zero,abs_one,one_mul,asC_norm]

lemma turnXY_det (θ : ℝ) : LinearMap.det (turnXYLinear θ) = 1 := by
  change (turnXYLinear θ).toContinuousLinearMap.det = 1
  rw [det_xy]
  change (turnXY θ (1,0)).1 * (turnXY θ (0,1)).2 -
    (turnXY θ (0,1)).1 * (turnXY θ (1,0)).2 = _
  simp [turnXY]
  nlinarith [cos_sq_add_sin_sq θ]

theorem turnXY_integral (θ : ℝ) (f : XY → ℂ) :
    (∫ y, f (turnXY θ y)) = ∫ y, f y := by
  have hn := (turnXY_det θ).trans_ne one_ne_zero
  have he : MeasurableEmbedding (turnXYLinear θ) :=
    ((turnXYLinear θ).equivOfDetNeZero hn).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  change (∫ y, f (turnXYLinear θ y)) = _
  rw [← he.integral_map,Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,turnXY_det]
  simp

end Dust.Clock
