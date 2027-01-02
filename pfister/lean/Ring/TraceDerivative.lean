import Ring.CovariantBase

noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
variable {F : Dust.Fields}

private lemma contract_as_trace (I A : Tensor) :
    matContract I A = Matrix.trace (A * Iᵀ) := by
  simp only [matContract,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Raising both tensor indices and reversing the trace in matrix notation. -/
theorem traceLift_matrix (hs : ∀ x i j, F.g x i j = F.g x j i)
    (hinv : ∀ x, F.g x * F.gi x = 1) (R : Dust.Fields.Components) (x : Space) :
    let A : Tensor := Matrix.of fun a b => R a b x
    (Matrix.of fun a b => F.traceLift R a b x) =
      F.gi x * A * (F.gi x)ᵀ - (matContract (F.gi x) A / 2) • F.gi x := by
  intro A
  have hr : (Matrix.of fun a b => F.raiseBoth R a b x) = F.gi x * A * (F.gi x)ᵀ := by
    rw [Matrix.mul_assoc]
    ext a b
    simp only [Dust.Fields.raiseBoth,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,A]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have ht : F.metricTrace (F.raiseBoth R) x = matContract (F.gi x) A := by
    change matContract (F.g x) (Matrix.of fun a b => F.raiseBoth R a b x) = _
    have hm : (F.gi x)ᵀ = F.gi x := Matrix.ext (fun a b => gi_symmetric hs hinv x b a)
    rw [hr,contract_as_trace,contract_as_trace,Matrix.mul_assoc (F.gi x * A),
      ← Matrix.transpose_mul,hinv,Matrix.transpose_one,Matrix.mul_one,hm,Matrix.trace_mul_comm]
  rw [← hr]
  ext a b
  simp only [Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Dust.Fields.traceLift,ht,gi_symmetric hs hinv x b a]
  ring

/-- Metric compatibility removes the derivative of the inverse metric
from the covariant derivative of the trace correction. -/
theorem covUp_trace {A : Metric} {t : Space → ℝ}
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
    (ha : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hp : ∀ i x, covUp F F.gi i x = 0) (ht : ContDiff ℝ ∞ t)
    (i : Index) (x : Space) :
    covUp F (fun y => A y - (t y / 2) • F.gi y) i x =
      covUp F A i x - (partialD i t x / 2) • F.gi x := by
  have hd : matD i (fun y => A y - (t y / 2) • F.gi y) x =
      matD i A x - ((partialD i t x / 2) • F.gi x + (t x / 2) • matD i F.gi x) := by
    ext a b
    have ht' := (ht.differentiable (by simp) x).hasFDerivAt.mul_const (2:ℝ)⁻¹
    have d := ((ha a b).differentiable (by simp) x).hasFDerivAt.fun_sub
      (ht'.fun_mul ((hi a b).differentiable (by simp) x).hasFDerivAt)
    simp only [matD,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,partialD,div_eq_mul_inv,d.fderiv,sub_apply,
      add_apply,smul_apply]
    ring
  have hz := congrArg (fun M : Tensor => (t x/2) • M) (hp i x)
  simp only [covUp,smul_add,smul_zero] at hz
  rw [covUp,hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [← sub_zero (covUp F A i x - (partialD i t x / 2) • F.gi x)]
  rw [← hz]
  rw [covUp]
  abel

end Dust.Spectral
