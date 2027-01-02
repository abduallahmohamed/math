import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace LargerSieve

/-- The ordered collision count includes the diagonal. -/
theorem collisions (S R : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ a ∈ S, f a ∈ R) (hr : R.Nonempty) :
    (S.card : ℝ)^2 / R.card ≤
      ∑ a ∈ S, ∑ b ∈ S, if f a = f b then (1 : ℝ) else 0 := by
  let n := fun i => ∑ a ∈ S with f a = i, (1 : ℝ)
  have total : ∑ i ∈ R, n i = S.card := by
    unfold n
    rw [sum_fiberwise_of_maps_to h]
    simp
  have cs := sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) n
  simp only [one_mul, one_pow, total, sum_const, nsmul_eq_mul, mul_one] at cs
  have pos : (0 : ℝ) < R.card := by exact_mod_cast card_pos.mpr hr
  rw [div_le_iff₀ pos, mul_comm, ← sum_fiberwise_of_maps_to h
    (fun a => ∑ b ∈ S, if f a = f b then (1 : ℝ) else 0)]
  refine cs.trans (le_of_eq (congrArg ((R.card : ℝ) * ·) ?_))
  apply sum_congr rfl
  intro i _
  rw [sq]
  unfold n
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2, one_mul, sum_filter]
  simp only [eq_comm]

/-- A pair of distinct points cannot contribute more than the log of the
    interval length, since the product of all contributing primes divides
    the positive difference. -/
theorem pair_lt (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {a b : ℕ} {B : ℝ} (hab : a < b) (hb : (b : ℝ) ≤ B) :
    (∑ p ∈ P, if a % p = b % p then Real.log p else 0) ≤ Real.log B := by
  let T := P.filter (fun p => a % p = b % p)
  have hT : ∀ p ∈ T, Nat.Prime p := fun p h => hp p (mem_filter.mp h).1
  have hd : (∏ p ∈ T, p) ∣ b - a :=
    prod_primes_dvd _ (fun p h => Nat.prime_iff.mp (hT p h))
      (fun p h => (Nat.modEq_iff_dvd' hab.le).mp (mem_filter.mp h).2)
  have hle : (∏ p ∈ T, p) ≤ b :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd).trans (Nat.sub_le b a)
  have pos : 0 < ∏ p ∈ T, p := prod_pos (fun p h => (hT p h).pos)
  have he : Real.log (↑(∏ p ∈ T, p) : ℝ) = ∑ p ∈ T, Real.log p := by
    rw [Nat.cast_prod]
    exact Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hT p h).ne_zero)
  rw [← sum_filter, ← he]
  exact Real.log_le_log (by exact_mod_cast pos) (le_trans (by exact_mod_cast hle) hb)

noncomputable def weight (p a b : ℕ) : ℝ := if a % p = b % p then Real.log p else 0

theorem upper (P S : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {B : ℝ} (hs : ∀ a ∈ S, (a : ℝ) ≤ B) :
    (∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ P, weight p a b) ≤
      (S.card : ℝ) * (S.card * Real.log B + ((∑ p ∈ P, Real.log p) - Real.log B)) := by
  let θ := ∑ p ∈ P, Real.log p
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a ha
  calc
    _ ≤ ∑ b ∈ S, (Real.log B + if a = b then θ - Real.log B else 0) := by
      apply sum_le_sum
      intro b hb
      rcases lt_trichotomy a b with h | h | h
      · rw [ite_eq_right h.ne, add_zero]
        exact pair_lt P hp h (hs b hb)
      · subst b
        simp [weight, θ]
      · rw [ite_eq_right h.ne', add_zero]
        simpa only [weight, eq_comm] using pair_lt P hp h (hs a ha)
    _ = _ := by simp [sum_add_distrib, ha, θ]

theorem lower (P S : Finset ℕ) (R : ℕ → Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hr : ∀ p ∈ P, (R p).Nonempty)
    (h : ∀ p ∈ P, ∀ a ∈ S, a % p ∈ R p) :
    (S.card : ℝ)^2 * (∑ p ∈ P, Real.log p / (R p).card) ≤
      ∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ P, weight p a b := by
  calc
    _ ≤ ∑ p ∈ P, ∑ a ∈ S, ∑ b ∈ S, weight p a b := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hpp
      have nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hp p hpp).one_lt.le)
      have hh := mul_le_mul_of_nonneg_right
        (collisions S (R p) (fun a => a % p) (h p hpp) (hr p hpp)) nn
      rw [← mul_div_assoc, ← div_mul_eq_mul_div]
      simp only [sum_mul, ite_mul, one_mul, zero_mul] at hh
      exact hh
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      exact sum_comm

/-- Gallagher's larger sieve for an arbitrary finite prime set. The sets R p
    may include classes not attained by S. No asymptotic hypothesis is used. -/
theorem gallagher (S P : Finset ℕ) (R : ℕ → Finset ℕ) (B : ℝ)
    (hs : S.Nonempty) (hb : ∀ a ∈ S, (a : ℝ) ≤ B)
    (hp : ∀ p ∈ P, Nat.Prime p) (h : ∀ p ∈ P, ∀ a ∈ S, a % p ∈ R p) :
    (S.card : ℝ) * ((∑ p ∈ P, Real.log p / (R p).card) - Real.log B) ≤
      (∑ p ∈ P, Real.log p) - Real.log B := by
  obtain ⟨a, ha⟩ := hs
  have hr : ∀ p ∈ P, (R p).Nonempty := fun p hpp => ⟨_, h p hpp a ha⟩
  have pos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨a, ha⟩)
  have hh := (lower P S R hp hr h).trans (upper P S hp hb)
  rw [sq, mul_assoc] at hh
  have hh' := le_of_mul_le_mul_left hh pos
  rw [mul_sub]
  linarith only [hh']

/-- A numerical bound once the sieve denominator is at least one. -/
theorem sifted (S P : Finset ℕ) (R : ℕ → Finset ℕ) (B Q : ℝ)
    (hB : 1 ≤ B) (hQ : 0 ≤ Q) (hb : ∀ a ∈ S, (a : ℝ) ≤ B)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, (p : ℝ) ≤ Q)
    (h : ∀ p ∈ P, ∀ a ∈ S, a % p ∈ R p)
    (hd : 1 ≤ (∑ p ∈ P, Real.log p / (R p).card) - Real.log B) :
    (S.card : ℝ) ≤ Real.log 4 * Q := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hQ)
  rcases S.eq_empty_or_nonempty with he | hs
  · simpa [he] using Chebyshev.theta_nonneg Q
  refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg S.card) hd) ?_
  refine le_trans (gallagher S P R B hs hb hp h) ?_
  refine le_trans (sub_le_self _ (Real.log_nonneg hB)) ?_
  unfold Chebyshev.theta
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hpp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hp p hpp).pos,
      (Nat.le_floor_iff hQ).mpr (hq p hpp)⟩, hp p hpp⟩
  · intro p hpp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hpp).2.one_lt.le)

/-- If only the points above Q obey the congruences, count the others
    separately. In particular Q = A √B gives an explicit square-root bound. -/
theorem siftedWithCutoff (S P : Finset ℕ) (R : ℕ → Finset ℕ) (B Q : ℝ)
    (hB : 1 ≤ B) (hQ : 0 ≤ Q) (hb : ∀ a ∈ S, 0 < a ∧ (a : ℝ) ≤ B)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, (p : ℝ) ≤ Q)
    (h : ∀ p ∈ P, ∀ a ∈ S, Q < (a : ℝ) → a % p ∈ R p)
    (hd : 1 ≤ (∑ p ∈ P, Real.log p / (R p).card) - Real.log B) :
    (S.card : ℝ) ≤ (1 + Real.log 4) * Q := by
  let small := S.filter (fun a : ℕ => (a : ℝ) ≤ Q)
  let large := S.filter (fun a : ℕ => ¬ (a : ℝ) ≤ Q)
  have hsmall : small ⊆ Icc 1 ⌊Q⌋₊ := by
    intro a ha
    obtain ⟨has, haQ⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨(hb a has).1, (Nat.le_floor_iff hQ).mpr haQ⟩
  have hs : (small.card : ℝ) ≤ Q := by
    have hle := card_le_card hsmall
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact le_trans (by exact_mod_cast hle) (Nat.floor_le hQ)
  have hl := sifted large P R B Q hB hQ (fun a ha => (hb a (mem_filter.mp ha).1).2)
    hp hq (fun p hpp a ha => h p hpp a (mem_filter.mp ha).1
      (lt_of_not_ge (mem_filter.mp ha).2)) hd
  have split : small.card + large.card = S.card := card_filter_add_card_filter_not (s := S) (fun a : ℕ => (a : ℝ) ≤ Q)
  rw [← split, Nat.cast_add, add_mul, one_mul]
  exact add_le_add hs hl

end LargerSieve
#print axioms LargerSieve.gallagher
#print axioms LargerSieve.siftedWithCutoff
