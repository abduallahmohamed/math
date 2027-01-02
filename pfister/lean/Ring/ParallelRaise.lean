import Ring.CovariantBase

noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000

variable {F : Dust.Fields} {A : Metric}

private lemma product_regular {U V : Metric}
    (hu : ∀ a b, ContDiff ℝ ∞ (fun y => U y a b))
    (hv : ∀ a b, ContDiff ℝ ∞ (fun y => V y a b)) (a b : Index) :
    ContDiff ℝ ∞ (fun y => (U y * V y) a b) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun l _ => (hu a l).mul (hv l b)

private lemma contract_trace (I A : Tensor) :
    matContract I A = (Iᵀ * A).trace := by
  unfold matContract
  rw [Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]

private lemma partial_trace {U : Metric}
    (hu : ∀ a b, ContDiff ℝ ∞ (fun y => U y a b)) (i : Index) (x : Space) :
    partialD i (fun y => (U y).trace) x = (matD i U x).trace :=
  slot_sum (v := fun a y => U y a a) (fun a => hu a a) i x

private lemma parallel_deriv (hp : ∀ i x, covUp F F.gi i x = 0) (i : Index) (x : Space) :
    matD i F.gi x = -(connMat F i x * F.gi x + F.gi x * (connMat F i x)ᵀ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← add_assoc]
  exact hp i x

variable (hi : ∀ a b, ContDiff ℝ ∞ (fun y => F.gi y a b))
    (ha : ∀ a b, ContDiff ℝ ∞ (fun y => A y a b))
    (hp : ∀ i x, covUp F F.gi i x = 0)
include hi ha hp

theorem cov_raise (i : Index) (x : Space) :
    covUp F (fun y => F.gi y * A y * (F.gi y)ᵀ) i x =
      F.gi x * covLow F A i x * (F.gi x)ᵀ := by
  have ht (a b : Index) : ContDiff ℝ ∞ (fun y => (F.gi y)ᵀ a b) := hi b a
  have hd : matD i (fun y => (F.gi y)ᵀ) x = (matD i F.gi x)ᵀ := rfl
  unfold covUp covLow
  rw [matD_mul (product_regular hi ha) ht,matD_mul hi ha,hd,parallel_deriv hp,
    Matrix.transpose_neg,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose]
  noncomm_ring

theorem partial_contract (i : Index) (x : Space) :
    partialD i (fun y => matContract (F.gi y) (A y)) x =
      matContract (F.gi x) (covLow F A i x) := by
  have ht (a b : Index) : ContDiff ℝ ∞ (fun y => (F.gi y)ᵀ a b) := hi b a
  have hd : matD i (fun y => (F.gi y)ᵀ) x = (matD i F.gi x)ᵀ := rfl
  simp_rw [contract_trace]
  rw [partial_trace (product_regular ht ha),matD_mul ht ha,hd,parallel_deriv hp,
    Matrix.transpose_neg,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,covLow]
  simp only [neg_mul,add_mul,mul_sub,Matrix.trace_add,Matrix.trace_neg,Matrix.trace_sub,
    ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle (F.gi x)ᵀ (A x) (connMat F i x)]
  ring

end Dust.Spectral
