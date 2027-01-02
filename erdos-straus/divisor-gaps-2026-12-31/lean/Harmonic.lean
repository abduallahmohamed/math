import Mertens
import Mathlib.Data.Nat.Sqrt

namespace Linnik
open Real Finset

/-- The loss from replacing N/p by its integer part is at most a quarter
when 4p ≤ N. Legendre's formula gives the integer part for free. -/
private theorem fac_weight (N p : ℕ) (hp : p.Prime) (hs : 4*p ≤ N) :
    (3*(N:ℝ))*(Real.log p / (p:ℝ)) ≤
      4*((N.factorial.factorization p : ℝ)*Real.log p) := by
  have hdiv : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
    have h := Finset.single_le_sum (f:=fun i : ℕ => N / p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Finset.Ico 1 (Nat.log p N + 2) by rw [mem_Ico]; omega)
    simpa using h
  have b : 3*N ≤ 4*(p*N.factorial.factorization p) := by
    have := Nat.mul_le_mul_left p hdiv
    have := Nat.div_add_mod N p
    have := Nat.mod_lt N hp.pos
    omega
  have br : 3*(N:ℝ) ≤ 4*((p:ℝ)*(N.factorial.factorization p:ℝ)) := by exact_mod_cast b
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [← mul_div_assoc, div_le_iff₀ pp]
  convert mul_le_mul_of_nonneg_right br (show 0 ≤ Real.log p by positivity) using 1
  ring

private theorem small_weight (N : ℕ) (hn : 0<N) (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ 4*p ≤ N) :
    3 * (∑ p ∈ S, Real.log p / (p:ℝ)) ≤ 4 * Real.log N := by
  have sub : S ⊆ N.factorial.primeFactors := by
    intro p hp
    obtain ⟨pr,le⟩ := h p hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos (by omega), N.factorial_ne_zero⟩
  have eq := Nat.prod_factorization_pow_eq_self N.factorial_ne_zero
  rw [Nat.prod_factorization_eq_prod_primeFactors] at eq
  have he : (∑ p ∈ N.factorial.primeFactors, (N.factorial.factorization p : ℝ) *
      Real.log p) = Real.log N.factorial := by
    have a : (N.factorial:ℝ) = ∏ p ∈ N.factorial.primeFactors, (p:ℝ)^N.factorial.factorization p := by
      exact_mod_cast eq.symm
    rw [a, Real.log_prod]
    · simp only [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have up : Real.log N.factorial ≤ (N:ℝ) * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by positivity)
  calc
    _ = ∑ p ∈ S, (3*(N:ℝ))*(Real.log p / (p:ℝ)) := by rw [← mul_sum]; ring
    _ ≤ ∑ p ∈ S, 4*((N.factorial.factorization p : ℝ)*Real.log p) :=
      sum_le_sum fun p hp => fac_weight N p (h p hp).1 (h p hp).2
    _ ≤ ∑ p ∈ N.factorial.primeFactors, 4*((N.factorial.factorization p : ℝ)*Real.log p) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 4 * Real.log N.factorial := by rw [← mul_sum,he]
    _ ≤ _ := by linarith

/-- A positive absolute lower bound for the harmonic mass of primes in
the interval (√Y,Y], deduced from the elementary factorial inequalities. -/
theorem harmonic : ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≤ Y ∧ Y < p^2) ∧ (1:ℝ)/4 ≤ ∑ p ∈ P, 1/(p:ℝ) := by
  obtain ⟨C,hC⟩ := Mertens.lower
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (12*C + 16*Real.log 4))
  refine ⟨M+2,?_⟩
  intro Y hy
  have yy : 1 < (Y:ℝ) := by exact_mod_cast (show 1<Y by omega)
  have yl := Real.log_pos yy
  have ly : 12*C + 16*Real.log 4 ≤ Real.log Y := by
    rw [← Real.log_exp (12*C + 16*Real.log 4)]
    exact Real.log_le_log (Real.exp_pos _) (hM.le.trans (Nat.cast_le.mpr (by omega)))
  let B := (range (Y+1)).filter Nat.Prime
  let A := B.filter fun p => p^2 ≤ Y
  let P := B.filter fun p => ¬ p^2 ≤ Y
  have ok : ∀ p ∈ P, p.Prime ∧ p ≤ Y ∧ Y < p^2 := by
    intro p hp
    obtain ⟨h,hn⟩ := mem_filter.mp hp
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact ⟨hp,Nat.le_of_lt_succ (mem_range.mp h),lt_of_not_ge hn⟩
  refine ⟨P,ok,?_⟩
  have ysp : 0 < Y.sqrt := Nat.sqrt_pos.mpr (by omega)
  have upper := small_weight (4*Y.sqrt) (by positivity) A (by
    intro p hp
    obtain ⟨h,le⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp h).2,Nat.mul_le_mul_left _ (Nat.le_sqrt'.mpr le)⟩)
  have sq : Real.log ((Y.sqrt:ℝ)^2) ≤ Real.log Y :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.sqrt_le' Y)
  rw [Real.log_pow] at sq
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at upper
  norm_num at sq
  have low := hC Y (by omega)
  have split : (∑ p ∈ A, Real.log p / (p:ℝ)) + (∑ p ∈ P, Real.log p / (p:ℝ))
      = ∑ p ∈ B, Real.log p / (p:ℝ) :=
    sum_filter_add_sum_filter_not B (fun p => p^2 ≤ Y) _
  have tail : (∑ p ∈ P, Real.log p / (p:ℝ)) ≤ Real.log Y * (∑ p ∈ P, 1/(p:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,le,_⟩ := ok p hp
    have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (Real.log_le_log pp (Nat.cast_le.mpr le)) pp.le
  apply le_of_mul_le_mul_left _ yl
  change Real.log Y - C ≤ ∑ p ∈ B, Real.log p / (p:ℝ) at low
  linarith

#print axioms harmonic
end Linnik
