import Ring.SobolevCoords
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Dust.Spectral

abbrev BoundedCoeff := Lp ℝ ∞ (volume : Measure Plane)

/-- Multiplication is linear and bounded in the coefficient as well as in the input. -/
def weakMul : BoundedCoeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).holderL volume ∞ 2 2

theorem weakMul_ae (a : BoundedCoeff) (f : Coeff) :
    weakMul a f =ᵐ[volume] fun p => a p • f p :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).coeFn_holder (r := 2) a f

theorem weakMul_norm : ‖weakMul‖ ≤ 1 := by
  unfold weakMul
  apply le_trans (ContinuousLinearMap.norm_holderL_le (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  change ‖x • y‖ ≤ 1 * ‖x‖ * ‖y‖
  rw [one_mul,norm_smul]

variable {a : Plane → ℝ} {K : ℝ}

def weakCoeff (hm : Measurable a) (hb : ∀ᵐ p ∂volume, ‖a p‖ ≤ K) : Coeff →L[ℝ] Coeff :=
  weakMul ((memLp_top_of_bound hm.aestronglyMeasurable K hb).toLp a)

theorem weakCoeff_ae (hm : Measurable a) (hb : ∀ᵐ p ∂volume, ‖a p‖ ≤ K) (f : Coeff) :
    weakCoeff hm hb f =ᵐ[volume] fun p => a p • f p := by
  let h := memLp_top_of_bound hm.aestronglyMeasurable K hb
  apply (weakMul_ae (h.toLp a) f).trans
  filter_upwards [h.coeFn_toLp] with p hp
  exact congrArg (· • f p) hp

theorem weakCoeff_bound (hm : Measurable a) (hK : 0 ≤ K) (hb : ∀ᵐ p ∂volume, ‖a p‖ ≤ K) :
    ‖weakCoeff hm hb‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weakCoeff_ae hm hb f, hb] with p hp hk
  rw [hp, norm_smul]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

end Dust.Spectral
#print axioms Dust.Spectral.weakCoeff_ae
#print axioms Dust.Spectral.weakCoeff_bound
#print axioms Dust.Spectral.weakMul_norm
