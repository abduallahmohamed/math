import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp

namespace Mertens
open Real Finset

theorem summable_log {r : ℝ} (hr : 1 < r) :
    Summable (fun x : ℕ => Real.log x / (x : ℝ)^r) := by
  let ε := (r-1)/2
  have ep : 0 < ε := by dsimp [ε]; linarith
  have re : 1 < r-ε := by dsimp [ε]; linarith
  apply Summable.of_nonneg_of_le _ _ ((Real.summable_one_div_nat_rpow.mpr re).mul_left (1/ε))
  · intro x
    positivity
  intro x
  by_cases h : x=0
  · simp [h]
    positivity
  have xp : 0 < (x:ℝ) := by positivity
  calc
    _ ≤ ((x:ℝ)^ε / ε) / (x:ℝ)^r := by
      exact div_le_div_of_nonneg_right (Real.log_le_rpow_div xp.le ep) (by positivity)
    _ = _ := by rw [Real.rpow_sub xp]; field_simp

theorem factorial_upper (N : ℕ) :
    Real.log N.factorial ≤ (N : ℝ) *
      (∑ p ∈ (range (N+1)).filter Nat.Prime, Real.log p / ((p:ℝ)-1)) := by
  have sub : N.factorial.primeFactors ⊆ (range (N+1)).filter Nat.Prime := by
    intro p h
    refine mem_filter.mpr ⟨mem_range.mpr ?_, Nat.prime_of_mem_primeFactors h⟩
    by_contra! bad
    exact (Finsupp.mem_support_iff.mp h) (Nat.factorization_factorial_eq_zero_of_lt (by omega))
  have eq := Nat.prod_factorization_pow_eq_self N.factorial_ne_zero
  rw [Nat.prod_factorization_eq_prod_primeFactors] at eq
  calc
    _ = Real.log (∏ p ∈ N.factorial.primeFactors, (p:ℝ)^N.factorial.factorization p) := by
      congr 1
      exact_mod_cast eq.symm
    _ = ∑ p ∈ N.factorial.primeFactors,
        (N.factorial.factorization p : ℝ) * Real.log p := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p h
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)
    _ ≤ ∑ p ∈ N.factorial.primeFactors, N * (Real.log p / ((p:ℝ)-1)) := by
      apply sum_le_sum
      intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      have e : (N.factorial.factorization p : ℝ) ≤ N / (↑(p-1 : ℕ) : ℝ) :=
        (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred h N)).trans Nat.cast_div_le
      rw [Nat.cast_sub h.one_lt.le, Nat.cast_one] at e
      rw [← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right e (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      have h : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have := sub_nonneg.mpr h
      positivity

theorem correction {p : ℕ} (hp : p.Prime) :
    Real.log p / ((p:ℝ)-1) ≤ Real.log p / (p:ℝ) + 2*(Real.log p / (p:ℝ)^2) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  have hl : 0 ≤ Real.log p := by positivity
  field_simp
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hp2)]

theorem lower : ∃ C:ℝ, ∀ N:ℕ, 1≤N → Real.log N - C ≤
    ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, Real.log p / (p:ℝ) := by
  let f := fun p : ℕ => Real.log p / (p:ℝ)^2
  have hf : Summable f := by
    simpa [f] using summable_log (r:=(2:ℝ)) (by norm_num)
  refine ⟨1 + 2 * ∑' p, f p, ?_⟩
  intro N hN
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  let P := (range (N+1)).filter Nat.Prime
  have h1 : Real.log N - 1 ≤ ∑ p ∈ P, Real.log p / ((p:ℝ)-1) := by
    apply le_of_mul_le_mul_left _ np
    rw [mul_sub, mul_one]
    have h := Real.le_sum_log_nat N
    rw [Real.sum_log_eq_log_factorial] at h
    exact h.trans (factorial_upper N)
  have h2 : (∑ p ∈ P, Real.log p / ((p:ℝ)-1)) ≤
      ∑ p ∈ P, (Real.log p / (p:ℝ) + 2 * f p) :=
    sum_le_sum (fun _ h => correction (mem_filter.mp h).2)
  rw [sum_add_distrib, ← mul_sum] at h2
  have h3 := hf.sum_le_tsum P (by intros; unfold f; positivity)
  change Real.log N - _ ≤ ∑ p ∈ P, _
  linarith
#print axioms lower
#print axioms summable_log
end Mertens
