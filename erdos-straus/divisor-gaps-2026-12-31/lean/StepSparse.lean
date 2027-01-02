import StepDefs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

namespace Stepanov
open Polynomial

variable {p A B : ℕ} [Fact p.Prime]

private noncomputable def part (a : Bool × Fin A × Fin B → ZMod p) (k : Bool) : (ZMod p)[X] :=
  ∑ t : Fin A × Fin B, C (a (k,t)) * X ^ (p*t.2.val) * X ^ t.1.val

private theorem part_zero (a : Bool × Fin A × Fin B → ZMod p) (k : Bool) :
    derivative^[A] (part a k) = 0 := by
  unfold part
  rw [iterate_derivative_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  let u : (ZMod p)[X] := C (a (k,t)) * X ^ (p*t.2.val)
  have du : derivative u = 0 := by
    unfold u
    rw [derivative_C_mul, derivative_X_pow, Nat.cast_mul]
    simp
  have mul (r : ℕ) (v : (ZMod p)[X]) : derivative^[r] (u*v) = u*(derivative^[r] v) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_mul, du,
        zero_mul, zero_add]
  have deg : natDegree (X ^ t.1.val : (ZMod p)[X]) < A := by
    rw [natDegree_X_pow]
    exact t.1.isLt
  change derivative^[A] (u*X ^ t.1.val) = 0
  rw [mul, iterate_derivative_eq_zero deg, mul_zero]

omit [Fact p.Prime] in
private theorem part_coeff (hp : 2*A+2 < p) (a : Bool × Fin A × Fin B → ZMod p)
    (k : Bool) (t : Fin A × Fin B) :
    (part a k).coeff (p*t.2.val+t.1.val) = a (k,t) := by
  unfold part
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
  · rw [mul_assoc, ← pow_add, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro s _ ne
    rw [mul_assoc, ← pow_add, coeff_C_mul_X_pow]
    apply ite_eq_right
    intro eq
    apply ne
    have ht : t.1.val < p := by omega
    have hs : s.1.val < p := by omega
    have e := congrArg (fun z => z % p) eq
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs] at e
    have j := Nat.eq_of_mul_eq_mul_left (show 0<p by omega)
      (show p*s.2.val=p*t.2.val by omega)
    exact Prod.ext (Fin.ext e.symm) (Fin.ext j)

/-- Split the two indicator layers of the auxiliary polynomial. The two components
are killed by A derivatives and retain every original coefficient. -/
theorem sparse (hp:2*A+2 < p) (f : (ZMod p)[X])
    (a : Bool × Fin A × Fin B → ZMod p) (ha : a≠0) :
    ∃ U V : (ZMod p)[X], aux f a = U + f ^ ((p-1)/2) * V ∧
      (derivative^[A]) U = 0 ∧ (derivative^[A]) V = 0 ∧ (U ≠ 0 ∨ V ≠ 0) := by
  refine ⟨part a false, part a true, ?_, part_zero a false, part_zero a true, ?_⟩
  · unfold aux part
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, add_comm]
    simp only [Bool.false_eq_true, ite_false, ite_true, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring
  · by_contra! h
    apply ha
    funext ⟨k,t⟩
    have e := part_coeff hp a k t
    cases k with
    | false => rw [h.1,coeff_zero] at e; exact e.symm
    | true => rw [h.2,coeff_zero] at e; exact e.symm

#print axioms sparse
end Stepanov
