import ShortUpper
import ShortLower
import DensitySandwich
import Mathlib.Data.Set.Card

namespace Density

/-- The coefficient of the main term for equality rows and their distinct inputs. -/
noncomputable def coefficient : ℝ :=
  (∏' p : Nat.Primes, if (p:ℕ) ∣ 84 then (1:ℝ) else 1 - 1 / (p.val:ℝ)^2) / 84

theorem coefficient_pos : 0 < coefficient := div_pos product_pos (by norm_num)

noncomputable def realMain (X : ℝ) : ℝ := Real.sqrt X * coefficient

theorem main_cast (X : ℕ) : realMain X = main X := by
  unfold realMain coefficient main
  ring

/-- Rounding the upper cutoff down to an integer changes the main term
by at most its coefficient. -/
theorem transfer {X C : ℝ} (hx : 1≤X) (hc : 0<C) (N : ℕ)
    (bound : |(N:ℝ)-main ⌊X⌋₊| ≤ C*(⌊X⌋₊:ℝ)^((1:ℝ)/4)) :
    |(N:ℝ)-realMain X| ≤ (C+coefficient)*X^((1:ℝ)/4) := by
  have hx' : 0 ≤ X := le_trans zero_le_one hx
  have fl := Nat.floor_le hx'
  have u := Real.sqrt_le_sqrt fl
  have v : Real.sqrt X ≤ Real.sqrt ⌊X⌋₊ + 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) ⌊X⌋₊), Real.sqrt_nonneg (⌊X⌋₊:ℝ),
      Nat.lt_floor_add_one X]
  have coef := coefficient_pos.le
  have gap : |realMain ⌊X⌋₊ - realMain X| ≤ coefficient := by
    unfold realMain
    exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right v coef],
      by linarith [mul_le_mul_of_nonneg_right u coef]⟩
  rw [← main_cast] at bound
  calc
    _ ≤ |(N:ℝ)-realMain ⌊X⌋₊| + |realMain ⌊X⌋₊ - realMain X| :=
      abs_sub_le _ _ _
    _ ≤ C*X^((1:ℝ)/4) + coefficient*X^((1:ℝ)/4) :=
      add_le_add (bound.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) fl (by norm_num)) hc.le))
        (gap.trans (le_mul_of_one_le_right coef (Real.one_le_rpow hx (by norm_num))))
    _ = _ := by ring

end Density

namespace Counts

/-- Count every marked row once for each choice of R. -/
def equalityRows (X : ℝ) : Set Data := {d | EqualityRow d ∧ (d.p:ℝ) ≤ X}

/-- The image forgets the choice of divisor and all the denominators. -/
def equalityInputs (X : ℝ) : Set ℕ := Data.p '' equalityRows X

private theorem lower (X : ℝ) (hx : 0≤X) (fin : (equalityRows X).Finite) :
    Density.count (Nat.sqrt ⌊X⌋₊ - 2) ≤ (equalityInputs X).ncard := by
  obtain ⟨s,hs,h⟩ := shortLower ⌊X⌋₊
  have sub : (↑(s.image Data.p) : Set ℕ) ⊆ equalityInputs X := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨d,⟨(hs d hd).1,(Nat.le_floor_iff hx).mp (hs d hd).2⟩,rfl⟩
  have b := Set.ncard_le_ncard sub (fin.image Data.p)
  rw [Set.ncard_coe_finset] at b
  exact h.trans b

/-- Theorem 3. The same fourth-root error bound holds simultaneously for all
marked rows attaining the lower equality and for the distinct inputs. -/
theorem equalityCount :
    ∃ B : ℝ, 0<B ∧ ∀ X : ℝ, 1≤X →
      (equalityRows X).Finite ∧ (equalityInputs X).Finite ∧
      |((equalityRows X).ncard:ℝ) - Density.realMain X| ≤ B*X^((1:ℝ)/4) ∧
      |((equalityInputs X).ncard:ℝ) - Density.realMain X| ≤ B*X^((1:ℝ)/4) := by
  obtain ⟨A,ha,upper⟩ := shortUpper
  obtain ⟨C,hc,bounds⟩ := Density.sandwich A ha
  refine ⟨C+Density.coefficient,add_pos hc Density.coefficient_pos,?_⟩
  intro X hx
  have hx0 := le_trans zero_le_one hx
  let x := ⌊X⌋₊
  have xp : 1≤x := Nat.le_floor (by simpa using hx)
  let U := (Density.count (Nat.sqrt x):ℝ) + A*(x:ℝ)^((1:ℝ)/4)
  have ub (s : Finset Data) (hs : (↑s : Set Data) ⊆ equalityRows X) :
      (s.card:ℝ) ≤ U := by
    apply upper x xp s
    intro d hd
    exact ⟨(hs hd).1,Nat.le_floor (hs hd).2⟩
  have fin : (equalityRows X).Finite := by
    by_contra h
    obtain ⟨s,sub,eq⟩ := Set.Infinite.exists_subset_card_eq h (⌊U⌋₊+1)
    have b := ub s sub
    rw [eq,Nat.cast_add,Nat.cast_one] at b
    exact (Nat.lt_floor_add_one _).not_ge b
  have hi : ((equalityRows X).ncard:ℝ) ≤ U := by
    rw [Set.ncard_eq_toFinset_card _ fin]
    exact ub _ (fun _ h => fin.mem_toFinset.mp h)
  have lo := lower X hx0 fin
  have le : (equalityInputs X).ncard ≤ (equalityRows X).ncard := Set.ncard_image_le fin
  refine ⟨fin,fin.image Data.p,?_,?_⟩
  · exact Density.transfer hx hc _ (bounds x _ xp (lo.trans le) hi)
  · exact Density.transfer hx hc _ (bounds x _ xp lo ((Nat.cast_le.mpr le).trans hi))

#print axioms equalityCount
end Counts
