import Ring.WeakPoisson

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

/-- A nonzero test of the source normalization and an independent zero-curl control. -/
theorem poisson_test {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    let f : ℝ × ℝ → ℝ := fun p => 1 - (p.1^2 + p.2^2)
    (∫ p in puncture 1, tested (weightX ε 1) (weightZ ε 1) f p) = -(2*π) ∧
    (∫ p in puncture 1, tested (force ε 1 0 1) (fun x z => -force ε 1 1 0 x z) f p) = 0 := by
  intro f
  have hr (x z : ℝ) (h : (x,z) ∈ puncture 1) :
      1/2 ≤ 1+ε*x ∧ 1+ε*x ≤ 2 := by
    have hd : x^2+z^2 ≤ 1^2 := h.2
    have hx : |x| ≤ 1 := by nlinarith [sq_abs x, sq_nonneg z]
    have ht : |ε*x| ≤ 1/2 := by
      rw [abs_mul, abs_of_pos he]
      exact (mul_le_of_le_one_right he.le hx).trans he'
    constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hz (t : ℝ) : f (1*cos t,1*sin t) = 0 := by simp [f, cos_sq_add_sin_sq]
  have h := weak_poisson zero_lt_one he (by norm_num) hr hf hz
  have h0 : f (0,0) = 1 := by norm_num [f]
  rw [h0,mul_one] at h
  exact h
end Dust.Finite
#print axioms Dust.Finite.poisson_test
