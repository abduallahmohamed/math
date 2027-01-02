import StepDefs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace Stepanov
open Polynomial
variable {p : ℕ} [Fact p.Prime]

private theorem scaled_pow (f : (ZMod p)[X]) (n : ℕ) :
    f * derivative (f^n) = C (n : ZMod p) * derivative f * f^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, pow_succ, Nat.cast_succ]
    ring

private theorem scaled_monomial (f : (ZMod p)[X]) (a : ZMod p) (j : ℕ) (k : Bool) :
    let M := C a * X ^ (p*j) * (if k then f ^ ((p-1)/2) else 1)
    f * derivative M = C (if k then (((p-1)/2:ℕ) : ZMod p) else 0) * derivative f * M := by
  have z : derivative (C a * X ^ (p*j)) = 0 := by
    rw [derivative_mul, derivative_C, derivative_X_pow]
    simp
  dsimp only
  rw [derivative_mul, z, zero_mul, zero_add, mul_left_comm f]
  cases k
  · simp
  · simp only [ite_true, scaled_pow]
    ring

private theorem scaled_column (f : (ZMod p)[X]) (a : ZMod p) (j : ℕ) (k : Bool)
    (i r : ℕ) :
    let M := C a * X ^ (p*j) * (if k then f ^ ((p-1)/2) else 1)
    f ^ r * derivative^[r] (M * X^i) = M * col f k i r := by
  intro M
  have scale : f * derivative M =
      C (if k then (((p-1)/2:ℕ) : ZMod p) else 0) * derivative f * M :=
    scaled_monomial f a j k
  induction r with
  | zero => simp [col]
  | succ r ih =>
    rw [Function.iterate_succ_apply', col, map_sub]
    let G := derivative^[r] (M * X ^ i)
    calc
      _ = f * derivative (f^r * G) - f * derivative (f^r) * G := by
        rw [derivative_mul, pow_succ]
        dsimp only [G]
        ring
      _ = f * derivative (M * col f k i r) - C (r : ZMod p) * derivative f *
          (M * col f k i r) := by
        rw [scaled_pow, mul_assoc (C (r : ZMod p) * derivative f)]
        dsimp only [G]
        rw [ih]
      _ = _ := by
        rw [derivative_mul, mul_add, ← mul_assoc f (derivative M), scale]
        ring

private theorem square_power_one (u : ZMod p) (hu : u ≠ 0) (sq : IsSquare u) :
    u ^ ((p-1)/2) = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
  · rw [show (p-1)/2=0 by omega, pow_zero]
  obtain ⟨v,hv⟩ := sq
  have nv : v ≠ 0 := by intro eq; simp [hv,eq] at hu
  rw [hv, ← pow_two, ← pow_mul, show 2*((p-1)/2)=p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one nv

theorem vanish {A B : ℕ} (f : (ZMod p)[X]) (a : Bool × Fin A × Fin B → ZMod p)
    (x : ZMod p) (hx : f.eval x ≠ 0) (sq : IsSquare (f.eval x)) (r : ℕ)
    (h : coeffSum f a r = 0) : (derivative^[r] (aux f a)).eval x = 0 := by
  have hc := square_power_one _ hx sq
  apply (mul_eq_zero.mp (show f.eval x ^ r * (derivative^[r] (aux f a)).eval x = 0 from ?_)).resolve_left (pow_ne_zero _ hx)
  calc
    _ = (coeffSum f a r).eval x := by
      rw [← eval_pow, ← eval_mul, aux, iterate_derivative_sum, Finset.mul_sum,
        eval_finsetSum, coeffSum, eval_finsetSum]
      apply Finset.sum_congr rfl
      intro t _
      rw [scaled_column]
      have pow : x ^ (p * t.2.2.val) = x ^ t.2.2.val := by rw [pow_mul, ZMod.pow_card]
      have cut : eval x (if t.1 then f ^ ((p-1)/2) else 1) = 1 := by
        split <;> simp [hc]
      simp only [eval_mul,cut,eval_pow,eval_X,pow,mul_one]
    _ = 0 := by rw [h, eval_zero]

#print axioms vanish
end Stepanov
