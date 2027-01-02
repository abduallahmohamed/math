import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

namespace Counts

/-- Every pair with b ≥ 3 and b^|j| ≤ X lies in a rectangle of
width at most X^(1/d) and height at most 2 log₃ X + 1 when |j| ≥ d. -/
theorem tailRectangle (d : ℕ) (hd : 0<d) (X : ℕ) (S : Finset (ℕ × ℤ))
    (h : ∀ t∈S, 3≤t.1 ∧ d≤t.2.natAbs ∧ t.1^t.2.natAbs≤X) :
    (S.card : ℝ) ≤ (X:ℝ)^(1/(d:ℝ)) * (2*(Nat.log 3 X : ℝ)+1) := by
  let B := ⌊(X:ℝ)^(1/(d:ℝ))⌋₊
  let L := Nat.log 3 X
  have sub : S ⊆ Finset.Icc 1 B ×ˢ Finset.Icc (-(L:ℤ)) (L:ℤ) := by
    intro t ht
    obtain ⟨bp,jl,pow⟩ := h t ht
    have pl := (Nat.pow_le_pow_right (show 0<t.1 by omega) jl).trans pow
    have bnd : t.1 ≤ B := by
      apply Nat.le_floor
      rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (show (0:ℝ)<d by exact_mod_cast hd), Real.rpow_natCast]
      exact_mod_cast pl
    have jnd : t.2.natAbs ≤ L :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left bp _).trans pow)
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    omega
  have bound := Finset.card_le_card sub
  rw [Finset.card_product,Nat.card_Icc,Int.card_Icc,
    show ((L:ℤ)+1- -(L:ℤ)).toNat=2*L+1 by omega,
    show B+1-1=B by omega] at bound
  calc
    (S.card:ℝ) ≤ (B:ℝ)*(2*(Nat.log 3 X:ℝ)+1) := by exact_mod_cast bound
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)

/-- Uniform tail estimate. The constant does not depend on X or on the
chosen finite collection. The loss e−1/d absorbs the logarithmic height. -/
theorem tailBound (d : ℕ) (hd : 0<d) (e : ℝ) (he : 1/(d:ℝ)<e) :
    ∃ A:ℝ, 0<A ∧ ∀ X:ℕ, 1≤X → ∀ S:Finset (ℕ × ℤ),
      (∀ t∈S, 3≤t.1 ∧ d≤t.2.natAbs ∧ t.1^t.2.natAbs≤X) →
      (S.card:ℝ) ≤ A*(X:ℝ)^e := by
  let δ := e-1/(d:ℝ)
  have dp : 0<δ := sub_pos.mpr he
  have lp : 0<Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨2/δ/Real.log 3+1,by positivity,?_⟩
  intro X hx S h
  have x1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have xp : (0:ℝ)<X := lt_of_lt_of_le zero_lt_one x1
  have logb : (Nat.log 3 X:ℝ) ≤ (X:ℝ)^δ / δ / Real.log 3 := by
    have m := Real.natLog_le_logb X 3
    rw [Real.logb] at m
    norm_num at m
    exact m.trans (div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div X dp) lp.le)
  have hgt : 2*(Nat.log 3 X:ℝ)+1 ≤ (2/δ/Real.log 3+1)*(X:ℝ)^δ := by
    calc
      _ ≤ 2*((X:ℝ)^δ / δ / Real.log 3)+(X:ℝ)^δ :=
        add_le_add (mul_le_mul_of_nonneg_left logb (by norm_num)) (Real.one_le_rpow x1 dp.le)
      _ = _ := by ring
  refine (tailRectangle d hd X S h).trans ?_
  calc
    _ ≤ (X:ℝ)^(1/(d:ℝ))*((2/δ/Real.log 3+1)*(X:ℝ)^δ) :=
      mul_le_mul_of_nonneg_left hgt (by positivity)
    _ = (2/δ/Real.log 3+1)*((X:ℝ)^(1/(d:ℝ))*(X:ℝ)^δ) := by ring
    _ = _ := by rw [← Real.rpow_add xp, show 1/(d:ℝ)+δ=e by unfold δ; ring]
#print axioms tailBound
end Counts
