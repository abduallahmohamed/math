import DenseSmooth
import Variance
import AddSieve
import RareCore

namespace Linnik

/-- Linnik's uniform bound for the number of primes with a large least nonresidue. -/
theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ X ∧ ∃ v, Offset.Least p v ∧ X^ε < (v:ℝ)) →
    (P.card:ℝ) ≤ C := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6/ε)
  obtain ⟨C,hC,T,hd⟩ := denseSmooth k
  refine ⟨max (2*C) ((T+2:ℝ)^ε⁻¹),lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro X hx P hp
  have xp : 0 < X := by linarith
  let Y := ⌊X^ε⌋₊
  have yf : (Y:ℝ) ≤ X^ε := Nat.floor_le (by positivity)
  have yu : X^ε < (Y:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases big : max T 2 ≤ Y
  · obtain ⟨S,mem,size⟩ := hd Y (by omega)
    have yl : (2:ℝ) ≤ Y := by exact_mod_cast (show 2 ≤ Y by omega)
    have yp : 0 < (Y:ℝ)^k := pow_pos (by linarith) _
    have e : 6 < ε * (k:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ he).mp hk
    have cut : ⌊X⌋₊^3 ≤ Y^k := by
      have hh : (⌊X⌋₊:ℝ)^3 ≤ (Y:ℝ)^k := by
        apply le_of_sq_le_sq _ yp.le
        calc
          _ = (⌊X⌋₊:ℝ)^6 := by ring
          _ ≤ X^6 := pow_le_pow_left₀ (by positivity) (Nat.floor_le xp.le) _
          _ = X^((6:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ X^(ε*(k:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num; exact e.le)
          _ = (X^ε)^k := Real.rpow_mul_natCast xp.le _ _
          _ ≤ ((Y:ℝ)^2)^k := pow_le_pow_left₀ (by positivity) (by nlinarith) _
          _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact_mod_cast hh
    have m := AddSieve.bound P S cut (by
      intro p h
      obtain ⟨pr,l,v,hv,_⟩ := hp p h
      exact ⟨pr,lt_of_le_of_lt (Nat.succ_le_of_lt hv.1) hv.2.1,Nat.le_floor l⟩)
      (fun n h => ⟨(mem n h).1,(mem n h).2.1⟩) (by
        intro p h n hn
        obtain ⟨pr,_,v,hv,lt⟩ := hp p h
        exact smoothJacobi pr hv (Nat.cast_lt.mp (yf.trans_lt lt)) (mem n hn).1 (mem n hn).2.2)
    have mr : (P.card:ℝ)*S.card ≤ 2*(Y:ℝ)^k := by exact_mod_cast m
    apply le_max_of_le_left
    apply le_of_mul_le_mul_right _ yp
    calc
      _ ≤ (P.card:ℝ)*(C*S.card) := mul_le_mul_of_nonneg_left size (by positivity)
      _ = C*((P.card:ℝ)*S.card) := by ring
      _ ≤ C*(2*(Y:ℝ)^k) := mul_le_mul_of_nonneg_left mr hC.le
      _ = _ := by ring
  · apply le_max_of_le_right
    have sub : P ⊆ Finset.Icc 1 ⌊X⌋₊ := by
      intro p h
      exact Finset.mem_Icc.mpr ⟨(hp p h).1.pos,Nat.le_floor (hp p h).2.1⟩
    have car := Finset.card_le_card sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at car
    apply (Nat.cast_le.mpr car).trans
    apply (Nat.floor_le xp.le).trans
    rw [Real.le_rpow_inv_iff_of_pos xp.le (by positivity) he]
    have : (Y:ℝ)+1 ≤ T+2 := by exact_mod_cast (show Y+1 ≤ T+2 by omega)
    exact yu.le.trans this
#print axioms uniform
end Linnik
