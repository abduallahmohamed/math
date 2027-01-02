import Ring.AxisIsolation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open Real Matrix
namespace Dust.Spectral
set_option maxHeartbeats 1200000

private def frame (θ : ℝ) : Tensor := Matrix.of fun i j => liftSpin θ (basis j) i

private lemma frame_orthogonal (θ : ℝ) : (frame θ)ᵀ * frame θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Index,Fin.sum_univ_four,Matrix.one_apply,Function.swap,frame,basis,
      liftSpin,spacePart,spin,rotation,xy,Pi.single_apply] <;>
    nlinarith [sin_sq_add_cos_sq θ]

private lemma frame_pair (θ : ℝ) (g : Tensor) (i j : Index) :
    ((frame θ)ᵀ * (g * frame θ)) i j =
      pairing g (liftSpin θ (basis i)) (liftSpin θ (basis j)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frame, Matrix.of_apply,
    Finset.mul_sum, pairing]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem spin_det {g : Metric}
    (hs : ∀ θ x v w, pairing (g (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
      pairing (g x) v w) (θ : ℝ) (x : Space) :
    (g (spin θ x)).det = (g x).det := by
  have h : (frame θ)ᵀ * (g (spin θ x) * frame θ) = g x := by
    ext i j
    rw [frame_pair,hs,pairing_basis]
  have hd := congrArg Matrix.det (frame_orthogonal θ)
  rw [Matrix.det_mul,Matrix.det_one] at hd
  rw [← h,Matrix.det_mul,Matrix.det_mul,mul_left_comm,hd,mul_one]
end Dust.Spectral
