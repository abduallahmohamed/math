import Ring.PairContinuous
import Ring.PairIntegrable
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {n : ℕ}

def pairOp (hn : n ≤ 2) : pairAmp →L[ℝ] spatialAmp := by
  have hc (A : pairAmp) := pairIntegral_cont hn A (pairDensity_measurable n A)
  have hb (A : pairAmp) (x : Space) : ‖pairIntegral n A x‖ ≤ |kernelConstant n| * ‖A‖ := by
    rw [Real.norm_eq_abs]
    exact (pairIntegral_bound hn A x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  let T : pairAmp →ₗ[ℝ] spatialAmp :=
    { toFun := fun A => BoundedContinuousFunction.ofNormedAddCommGroup _ (hc A) _ (hb A)
      map_add' := by
        intro A B
        ext x
        change pairIntegral n (A+B) x = pairIntegral n A x + pairIntegral n B x
        have he : pairDensity n (A+B) x = fun z => pairDensity n A x z + pairDensity n B x z := by
          funext z
          by_cases h : z = 0 <;> simp [pairDensity,pairValue,h,mul_add]
        rw [pairIntegral,he,integral_add (pairDensity_integrable hn A x)
          (pairDensity_integrable hn B x),mul_add]
        rfl
      map_smul' := by
        intro r A
        ext x
        change pairIntegral n (r • A) x = r * pairIntegral n A x
        have he : pairDensity n (r • A) x = fun z => r * pairDensity n A x z := by
          funext z
          by_cases h : z = 0 <;> simp [pairDensity,pairValue,h,mul_left_comm r]
        rw [pairIntegral,he,integral_const_mul,mul_left_comm]
        rfl }
  exact T.mkContinuous |kernelConstant n| fun A =>
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hc A) (by positivity) (hb A)

theorem pairOp_apply (hn : n ≤ 2) (A : pairAmp) (x : Space) :
    pairOp hn A x = pairIntegral n A x := rfl
end Dust.Spectral
