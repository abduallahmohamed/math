import StepDefs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.GroupWithZero.Basic

namespace Stepanov
open Polynomial

variable {p A B D : ℕ} [Fact p.Prime]

theorem col_degree (f : (ZMod p)[X]) (hd : f.natDegree ≤ 14) (k : Bool) (i r : ℕ) :
    (col f k i r).natDegree ≤ i+14*r := by
  induction r with
  | zero =>
    rw [col, natDegree_X_pow]
    omega
  | succ r ih =>
    rw [col]
    apply (natDegree_add_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · have := natDegree_derivative_le (col f k i r)
      omega
    · refine (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans ?_
      have := natDegree_derivative_le f
      omega

theorem coeffSum_degree (f : (ZMod p)[X]) (hd : f.natDegree ≤ 14)
    (a : Bool × Fin A × Fin B → ZMod p) {r : ℕ} (hr : r < D) :
    (coeffSum f a r).natDegree < A+B+14*D := by
  apply Nat.lt_of_le_of_lt (m := A+B+14*r)
  · unfold coeffSum
    apply natDegree_sum_le_of_forall_le
    intro t _
    refine natDegree_mul_le.trans ?_
    refine (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))
      (col_degree f hd t.1 t.2.1.val r)).trans ?_
    omega
  · omega

/-- Choose a nonzero coefficient array by counting images of the truncated
coefficient map over the finite field. The degree estimate makes truncation exact. -/
theorem constraints (f : (ZMod p)[X]) (hd : f.natDegree ≤ 14)
    (h : D*(A+B+14*D)<2*A*B) :
    ∃ a : Bool × Fin A × Fin B → ZMod p, a ≠ 0 ∧ ∀ r<D, coeffSum f a r = 0 := by
  let T := Bool × Fin A × Fin B
  let U := Fin D × Fin (A+B+14*D)
  let F : (T → ZMod p) → (U → ZMod p) := fun a u =>
    (coeffSum f a u.1.val).coeff u.2.val
  have size : Fintype.card (U → ZMod p) < Fintype.card (T → ZMod p) := by
    dsimp [U,T]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, ZMod.card]
    exact pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (by rw [← mul_assoc]; exact h)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F size
  refine ⟨a-b, sub_ne_zero.mpr ne, ?_⟩
  intro r hr
  have sub : coeffSum f (a-b) r = coeffSum f a r - coeffSum f b r := by
    simp only [coeffSum, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  ext j
  rw [coeff_zero]
  by_cases hj : j < A+B+14*D
  · rw [sub, coeff_sub, sub_eq_zero]
    exact congrFun eq (⟨r,hr⟩,⟨j,hj⟩)
  exact coeff_eq_zero_of_natDegree_lt ((coeffSum_degree f hd (a-b) hr).trans_le (le_of_not_gt hj))

#print axioms constraints
end Stepanov
