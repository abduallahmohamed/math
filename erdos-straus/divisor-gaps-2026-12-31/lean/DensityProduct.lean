import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries

namespace Density
open ArithmeticFunction

theorem sum_norm_sqfree : Summable (fun d : ℕ =>
    ‖(if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0)‖) := by
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) ?_
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  intro d
  split_ifs
  · rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one (n:=d)) (sq_nonneg _)
  · rw [norm_zero]
    positivity

theorem hasProduct : HasProd
    (fun p : Nat.Primes => if (p:ℕ) ∣ 84 then (1:ℝ) else 1 - 1 / (p.val:ℝ)^2)
    (∑' d : ℕ, if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0) := by
  let f : ℕ → ℝ := fun d => if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0
  have one : f 1 = 1 := by simp [f]
  have mul : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m * f n := by
    intro m n h
    dsimp [f]
    simp only [Nat.coprime_mul_iff_left, isMultiplicative_moebius.map_mul_of_coprime h,
        Int.cast_mul,Nat.cast_mul,mul_pow]
    split_ifs <;> first | tauto | simp [div_mul_div_comm]
  have eul := EulerProduct.eulerProduct_hasProd one mul sum_norm_sqfree (by simp [f])
  have loc (p : Nat.Primes) : (∑' e : ℕ, f (p.val ^ e)) =
      if (p:ℕ) ∣ 84 then (1:ℝ) else 1 - 1 / (p.val:ℝ)^2 := by
    rw [tsum_eq_sum (s := {0,1})]
    · rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1),pow_zero,pow_one,one]
      dsimp [f]
      simp only [p.property.coprime_iff_not_dvd,moebius_apply_prime p.property]
      by_cases hp : (p:ℕ) ∣ 84 <;> simp [hp,sub_eq_add_neg,neg_div]
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [f,moebius_apply_prime_pow p.property hi.1,hi.2]
  simp_rw [loc] at eul
  exact eul

theorem product : (∑' d : ℕ, if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0) =
    ∏' p : Nat.Primes, if (p:ℕ) ∣ 84 then (1:ℝ) else 1 - 1 / (p.val:ℝ)^2 :=
  hasProduct.tprod_eq.symm

#print axioms hasProduct
#print axioms product
end Density

namespace Density
open Finset ArithmeticFunction

/-- Absolute truncation error by comparison with the telescoping inverse-square majorant. -/
theorem truncation_84 (k : ℕ) :
    |(∑' d : ℕ, if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0) -
      ∑ d ∈ range (k+1), (if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0)| ≤
    2 / ((k:ℝ)+1) := by
  let f : ℕ → ℝ := fun d => if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0
  have sm : Summable f := sum_norm_sqfree.of_norm
  refine le_of_tendsto (sm.hasSum.tendsto_sum_nat.sub_const (∑ d ∈ range (k+1), f d)).abs ?_
  filter_upwards [Filter.eventually_ge_atTop (k+1)] with n hn
  have ie : Ico (k+1) n = Ioo k n := by ext; simp
  rw [← sum_range_add_sum_Ico f hn,add_sub_cancel_left,ie]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (sum_Ioo_inv_sq_le k n))
  intro d hd
  dsimp [f]
  split_ifs
  · rw [abs_div,abs_of_nonneg (sq_nonneg (d:ℝ)),← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one (n:=d)) (sq_nonneg _)
  · rw [abs_zero]
    positivity

theorem product_pos : 0 <
    ∏' p : Nat.Primes, if (p:ℕ) ∣ 84 then (1:ℝ) else 1 - 1 / (p.val:ℝ)^2 := by
  rw [← product]
  have b := truncation_84 2
  have small : (∑ d ∈ range (2+1), (if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0)) = 1 := by
    norm_num [sum_range_succ,show ¬ Nat.Coprime 2 84 by decide]
  rw [small] at b
  have z := (abs_le.mp b).1
  norm_num at z
  linarith

#print axioms product_pos
end Density
