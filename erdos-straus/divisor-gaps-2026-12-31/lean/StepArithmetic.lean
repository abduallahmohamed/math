import StepDefs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Sqrt

namespace Stepanov
open Polynomial
variable {p A B D : ℕ} [Fact p.Prime]

theorem degree_aux (f : (ZMod p)[X]) (hd : f.natDegree ≤ 14)
    (a : Bool × Fin A × Fin B → ZMod p) :
    (aux f a).natDegree ≤ p*B+7*p+A := by
  unfold aux
  apply natDegree_sum_le_of_forall_le
  intro t _
  have h₁ : (if t.1 then f ^ ((p-1)/2) else (1 : (ZMod p)[X])).natDegree ≤ 7*p := by
    split
    · rw [natDegree_pow]
      have h := Nat.mul_le_mul_left ((p-1)/2) hd
      omega
    · simp
  have h₂ := Nat.mul_le_mul_left p t.2.2.isLt.le
  have h₃ := t.2.1.isLt.le
  refine (natDegree_mul_le).trans ?_
  apply Nat.add_le_add _ (by rw [natDegree_X_pow]; exact h₃)
  refine (natDegree_mul_le).trans ?_
  apply Nat.add_le_add _ h₁
  exact (natDegree_mul_le).trans (by rw [natDegree_C,natDegree_X_pow,zero_add]; exact h₂)

/-- Parameters for the auxiliary polynomial. We can afford the slack
    of a whole degree in D, with B on the order of p to the one fourth. -/
theorem parameters {n : ℕ} (hn : 1000000 ≤ n) :
    ∃ A B D : ℕ, 2*A+2 < n ∧ D < n ∧ D*(A+B+14*D)<2*A*B ∧
      A ≤ n ∧ 1 ≤ D ∧ D+1=2*B ∧ n≤D^4 := by
  let B := n.sqrt.sqrt
  let D := 2*B-1
  have hl : 1000 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hb : 31 ≤ B := Nat.le_sqrt.mpr (by omega)
  have eq : D+1=2*B := by unfold D; omega
  have h1 : B*B ≤ n.sqrt := Nat.sqrt_le _
  have h2 := Nat.sqrt_le n
  have h3 : 1000*n.sqrt ≤ n := (Nat.mul_le_mul_right _ hl).trans h2
  have h4 : B ≤ n.sqrt := by nlinarith
  refine ⟨60*(B*B),B,D,by omega,by omega,?_,by omega,by omega,eq,?_⟩
  · rw [show 2*(60*(B*B))*B=60*(B*B)*(D+1) by rw [eq]; ring]
    have h5 := Nat.mul_le_mul (show D≤2*B by omega) (show B+14*D≤29*B by omega)
    nlinarith
  · have h6 : n.sqrt+1 ≤ D*D := by
      exact (Nat.lt_succ_sqrt _).trans_le
        (Nat.mul_le_mul (show B+1 ≤ D by omega) (by omega))
    rw [show D^4 = D*D*(D*D) by ring]
    exact (Nat.lt_succ_sqrt _).le.trans (Nat.mul_le_mul h6 h6)

#print axioms degree_aux
#print axioms parameters
end Stepanov
