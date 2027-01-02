import OffDiag
import Seed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

open scoped NumberTheorySymbols
open Finset

namespace AddSieve

private theorem diag (p N : ℕ) :
    (∑ n ∈ Icc 1 N, J((n:ℤ) | p) * J((n:ℤ) | p)) ≤ (N:ℤ) := by
  calc
    _ ≤ ∑ _n ∈ Icc 1 N, (1:ℤ) := by
      apply sum_le_sum
      intro n _
      rcases jacobiSym.trichotomy (n:ℤ) p with h|h|h <;> rw [h] <;> norm_num
    _ = _ := by simp

private theorem secondMoment (P : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (∑ p ∈ P, J((n:ℤ) | p))^2) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 N, J((n:ℤ) | p) * J((n:ℤ) | q) := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

/-- A second moment over complete periods bounds simultaneous character-one sets. -/
theorem bound
    {X N : ℕ} (P S : Finset ℕ) (big : X^3 ≤ N)
    (pr : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X)
    (sm : ∀ n ∈ S, 0 < n ∧ n ≤ N)
    (hit : ∀ p ∈ P, ∀ n ∈ S, J((n:ℤ) | p) = 1) :
    P.card * S.card ≤ 2 * N := by
  by_cases pe : P.card = 0
  · simp [pe]
  have card : P.card ≤ X := by
    have sub : P ⊆ Icc 1 X := by
      intro p hp
      exact mem_Icc.mpr ⟨(pr p hp).1.pos, (pr p hp).2.2⟩
    simpa using card_le_card sub
  have cube : (P.card:ℤ) * X^2 ≤ N := by
    exact_mod_cast ((Nat.mul_le_mul_right (X^2) card).trans
      (by rw [← pow_succ']; exact big))
  have row (p : ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, ∑ n ∈ Icc 1 N, J((n:ℤ) | p) * J((n:ℤ) | q)) ≤ 2 * (N:ℤ) := by
    calc
      _ ≤ ∑ q ∈ P, ((X:ℤ)^2 + if p = q then (N:ℤ) else 0) := by
        apply sum_le_sum
        intro q hq
        by_cases eq : p = q
        · subst q
          rw [ite_eq_left rfl]
          exact (diag p N).trans (le_add_of_nonneg_left (sq_nonneg _))
        rw [ite_eq_right eq, add_zero, sq]
        apply (offDiag (pr p hp).1 (pr q hq).1 (pr p hp).2.1 eq N).trans
        exact_mod_cast Nat.mul_le_mul (pr p hp).2.2 (pr q hq).2.2
      _ = (P.card:ℤ) * X^2 + N := by simp [sum_add_distrib, hp]
      _ ≤ _ := by omega
  have sub : S ⊆ Icc 1 N := by
    intro n hn
    exact mem_Icc.mpr (sm n hn)
  have total : (P.card:ℤ) * (P.card * S.card) ≤ (P.card:ℤ) * (2 * N) := by
    calc
      _ = ∑ _n ∈ S, (P.card:ℤ)^2 := by simp; ring
      _ = ∑ n ∈ S, (∑ p ∈ P, J((n:ℤ) | p))^2 := by
        apply sum_congr rfl
        intro n hn
        rw [sum_congr rfl (show ∀ p ∈ P, J((n:ℤ) | p) = 1 from fun p hp => hit p hp n hn)]
        simp
      _ ≤ ∑ n ∈ Icc 1 N, (∑ p ∈ P, J((n:ℤ) | p))^2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
      _ = _ := secondMoment P N
      _ ≤ ∑ _p ∈ P, 2 * (N:ℤ) := sum_le_sum row
      _ = _ := by simp
  have pos : 0 < (P.card:ℤ) := by omega
  exact_mod_cast (le_of_mul_le_mul_left total pos)

#print axioms bound
end AddSieve
