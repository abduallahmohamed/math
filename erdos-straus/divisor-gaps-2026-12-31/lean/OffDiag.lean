import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped NumberTheorySymbols
open Finset
namespace AddSieve

/-- Complete periods cancel. The remaining terms cost at most one period. -/
private theorem periodBound {m : ℕ} [NeZero m] (f : ZMod m → ℤ)
    (zero : ∑ x, f x = 0) (up : ∀ x, f x ≤ 1) (n : ℕ) :
    (∑ k ∈ range n, f k) ≤ (m : ℤ) := by
  have full : ∑ k ∈ range m, f k = 0 := by
    refine Eq.trans ?_ zero
    exact sum_bij' (fun k _ => (k : ZMod m)) (fun x _ => x.val)
      (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
      (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
      (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases le : n ≤ m
    · calc
        _ ≤ ∑ _ ∈ range n, (1:ℤ) := sum_le_sum (fun k _ => up k)
        _ = (n:ℤ) := by simp
        _ ≤ _ := by omega
    · have pos := NeZero.pos m
      have step := ih (n-m) (by omega)
      rw [← Nat.add_sub_of_le (show m ≤ n by omega), sum_range_add, full, zero_add]
      simpa using step

/-- Distinct prime characters are orthogonal on a full period by CRT. -/
theorem offDiag {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : 2 < p)
    (neq : p ≠ q) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, J((n:ℤ) | p) * J((n:ℤ) | q)) ≤ (p:ℤ)*q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr neq)
  let g : ZMod p × ZMod q → ℤ := fun x =>
    quadraticChar (ZMod p) x.1 * quadraticChar (ZMod q) x.2
  let f : ZMod (p*q) → ℤ := fun x => g (e x)
  have zero : ∑ x, f x = 0 := by
    refine (e.toEquiv.sum_comp g).trans ?_
    have z := quadraticChar_sum_zero (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [g, ← sum_mul, z, zero_mul, sum_const_zero]
  have ev (k : ℕ) : f k = J((k:ℤ) | p) * J((k:ℤ) | q) := by
    simp [f, g, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  have up (x : ZMod (p*q)) : f x ≤ 1 := by
    rw [← ZMod.natCast_zmod_val x, ev, ← jacobiSym.mul_right]
    rcases jacobiSym.trichotomy (↑x.val) (p*q) with h|h|h <;> omega
  have b := periodBound f zero up (N+1)
  rw [sum_range_succ'] at b
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  have f0 : f 0 = 0 := by simpa [jacobiSym.zero_left hp.one_lt] using ev 0
  rw [show f ((0:ℕ):ZMod (p*q)) = 0 by simpa using f0, add_zero] at b
  simp only [ev,
    Nat.cast_mul] at b
  simpa only [Nat.add_sub_cancel, add_comm 1] using b
end AddSieve

#print axioms AddSieve.offDiag
