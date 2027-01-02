import Ring.SpinFrame

noncomputable section
namespace Dust.Spectral

def spinSum (θ : ℝ) (a : Index) (f : Index → ℝ) := ∑ i, liftSpin θ (basis a) i * f i

open Matrix

theorem spinSum_dot (θ : ℝ) (f g : Index → ℝ) :
    (∑ a, spinSum θ a f * spinSum θ a g) = ∑ i, f i * g i := by
  change ((spinFrame θ)ᵀ *ᵥ f) ⬝ᵥ ((spinFrame θ)ᵀ *ᵥ g) = f ⬝ᵥ g
  rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,
    mul_eq_one_comm.mp (spinFrame_orthogonal θ),one_mulVec]

theorem spinSum_trace (θ : ℝ) (f : Index → Index → ℝ) :
    (∑ a, spinSum θ a (fun i => spinSum θ a (f i))) = ∑ i, f i i := by
  let F : Tensor := Matrix.of f
  have h (i j) : spinSum θ j (f i) = (F * spinFrame θ) i j := by
    simp only [spinSum,Matrix.mul_apply,F,spinFrame,Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [h]
  change ((spinFrame θ)ᵀ * (F * spinFrame θ)).trace = F.trace
  rw [trace_mul_cycle',← Matrix.mul_assoc,
    mul_eq_one_comm.mp (spinFrame_orthogonal θ),one_mul]

end Dust.Spectral
