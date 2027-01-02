import Ring.Stress
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Matrix
namespace Dust.Fields

private def detRows : ContinuousMultilinearMap ℝ (fun _ : Index => Vec) ℝ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap,
    Continuous.matrix_det (A := fun x : Index → Vec => Matrix.of x) continuous_id⟩

private lemma detRows_deriv {g : Metric} {x : Space}
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    DifferentiableAt ℝ (fun y => (g y).det) x ∧
    ∀ b, partialD b (fun y => (g y).det) x =
      ∑ i, ((g x).updateRow i (fun j => partialD b (fun y => g y i j) x)).det := by
  let r : Space → Index → Vec := fun y i j => g y i j
  have hr : HasFDerivAt r (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi
      fun j => fderiv ℝ (fun y => g y i j) x) x :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => (hd i j).hasFDerivAt
  have h := (detRows.hasFDerivAt (r x)).comp x hr
  refine ⟨h.differentiableAt,?_⟩
  intro b
  change fderiv ℝ (detRows ∘ r) x (spacePart (basis b)) = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.linearDeriv_apply]
  rfl

private lemma det_update_row {A B : Tensor} (hi : A * B = 1) (i : Index) (v : Vec) :
    (A.updateRow i v).det = (∑ j, v j * B j i) * A.det := by
  let c := v ᵥ* B
  have he : (∑ k, c k • A k) = v := by
    rw [show (∑ k, c k • A k) = c ᵥ* A from (Matrix.vecMul_eq_sum _ _).symm]
    exact (Matrix.vecMul_vecMul _ _ _).trans (by rw [mul_eq_one_comm.mp hi,Matrix.vecMul_one])
  calc
    _ = (A.updateRow i (∑ k, c k • A k)).det := by rw [he]
    _ = _ := Matrix.det_updateRow_sum A i c

variable (F : Fields)

private lemma trace_formula {x : Space} (hs : ∀ i j, F.g x i j = F.g x j i)
    (hi : F.g x * F.gi x = 1) (b : Index) :
    (∑ a, F.Γ a a b x) =
      (∑ i, ∑ j, partialD b (fun y => F.g y i j) x * F.gi x j i) / 2 := by
  have ht : (F.g x)ᵀ = F.g x := Matrix.ext (fun i j => hs j i)
  have hu : (F.gi x)ᵀ * F.g x = 1 := by
    simpa [Matrix.transpose_mul,ht] using congrArg Matrix.transpose hi
  have hv : (F.gi x)ᵀ = F.gi x := by
    calc
      _ = (F.gi x)ᵀ * (F.g x * F.gi x) := by rw [hi,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hsym (i j : Index) : F.gi x i j = F.gi x j i := congrArg (fun M => M j i) hv
  have hcancel : (∑ a, ∑ l, F.gi x a l * partialD a (fun y => F.g y l b) x) =
      ∑ a, ∑ l, F.gi x a l * partialD l (fun y => F.g y a b) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· * _) (hsym j i)
  unfold Γ
  simp only [div_eq_mul_inv,← Finset.sum_mul,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hcancel,add_sub_cancel_left,Finset.sum_comm]
  simp only [mul_comm]

theorem det_partialD {x : Space} (hs : ∀ i j, F.g x i j = F.g x j i)
    (hi : F.g x * F.gi x = 1)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => F.g y i j) x) (b : Index) :
    partialD b (fun y => (F.g y).det) x = 2 * (∑ a, F.Γ a a b x) * (F.g x).det := by
  rw [(detRows_deriv (g:=F.g) hd).2 b,F.trace_formula hs hi]
  simp only [det_update_row hi,← Finset.sum_mul]
  ring

theorem connection_trace {x : Space} (hs : ∀ i j, F.g x i j = F.g x j i)
    (hi : F.g x * F.gi x = 1)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => F.g y i j) x)
    (hn : (F.g x).det < 0) (b : Index) :
    (∑ a, F.Γ a a b x) =
      partialD b (fun y => Real.sqrt (-(F.g y).det)) x / Real.sqrt (-(F.g x).det) := by
  have hp := neg_pos.mpr hn
  have hq := Real.sqrt_pos.mpr hp
  have hg := (detRows_deriv (g:=F.g) hd).1
  have hm := F.det_partialD hs hi hd b
  unfold partialD at *
  rw [fderiv_sqrt hg.fun_neg hp.ne',fderiv_fun_neg,smul_apply,
    neg_apply,smul_eq_mul,hm]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-- Pointwise divergence in the stationary chart. No division by the density is needed. -/
theorem continuity_weighted {x : Space} (hs : ∀ i j, F.g x i j = F.g x j i)
    (hi : F.g x * F.gi x = 1)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => F.g y i j) x)
    (hn : (F.g x).det < 0)
    (hr : DifferentiableAt ℝ F.rho x)
    (hu : ∀ a, DifferentiableAt ℝ (fun y => F.u y a) x) :
    Real.sqrt (-(F.g x).det) * F.continuity x =
      ∑ a, partialD a (fun y => Real.sqrt (-(F.g y).det) * F.rho y * F.u y a) x := by
  have hp := neg_pos.mpr hn
  have hq := Real.sqrt_pos.mpr hp
  have hg := (detRows_deriv (g:=F.g) hd).1.fun_neg.sqrt hp.ne'
  unfold continuity
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun a b => F.Γ a a b x * F.rho x * F.u x b),
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Finset.sum_mul,F.connection_trace hs hi hd hn]
  simp_rw [mul_assoc (Real.sqrt _) (F.rho _) (F.u _ a)]
  rw [partialD_prod hg (hr.fun_mul (hu a))]
  field_simp

theorem continuity_iff_weighted {x : Space} (hs : ∀ i j, F.g x i j = F.g x j i)
    (hi : F.g x * F.gi x = 1)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => F.g y i j) x)
    (hn : (F.g x).det < 0)
    (hr : DifferentiableAt ℝ F.rho x)
    (hu : ∀ a, DifferentiableAt ℝ (fun y => F.u y a) x) :
    F.continuity x = 0 ↔
      (∑ a, partialD a (fun y => Real.sqrt (-(F.g y).det) * F.rho y * F.u y a) x) = 0 := by
  rw [← F.continuity_weighted hs hi hd hn hr hu, mul_eq_zero,
    or_iff_right (Real.sqrt_pos.mpr (neg_pos.mpr hn)).ne']

end Dust.Fields
