import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Density

theorem residue (Y d : ℕ) (dp : 0<d) (co : Nat.Coprime d 84) :
    |(((Finset.range (Y+1)).filter (fun n => n%84=17 ∧ d^2 ∣ n)).card : ℝ) - (Y:ℝ)/(84*d^2)| ≤ 1 := by
  have cp : Nat.Coprime 84 (d^2) := co.symm.pow_right 2
  let m := 84 * d^2
  have mp : 0<m := Nat.mul_pos (by decide) (pow_pos dp _)
  let r := (Nat.chineseRemainder cp 17 0).val
  have e : (Finset.range (Y+1)).filter (fun n => n%84=17 ∧ d^2 ∣ n) =
      (Finset.range (Y+1)).filter (fun n => n ≡ r [MOD m]) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro ⟨h,v⟩
      exact Nat.chineseRemainder_modEq_unique cp (a:=17) h (Nat.modEq_zero_iff_dvd.mpr v)
    · intro h
      obtain ⟨u,v⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cp).mpr h
      exact ⟨u.trans (Nat.chineseRemainder cp 17 0).prop.1,
        Nat.modEq_zero_iff_dvd.mp (v.trans (Nat.chineseRemainder cp 17 0).prop.2)⟩
  rw [e, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ mp]
  let k := (Y+1)/m + if r%m < (Y+1)%m then 1 else 0
  have h : k*m ≤ Y+m ∧ Y ≤ k*m+m := by
    have a := Nat.div_add_mod (Y+1) m
    rw [Nat.mul_comm m] at a
    have b := Nat.mod_lt (Y+1) mp
    unfold k
    rw [Nat.add_mul]
    split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega
  have hm : 0 < (m:ℝ) := by exact_mod_cast mp
  have h₁ : (k:ℝ)*m ≤ Y+(m:ℝ) := by exact_mod_cast h.1
  have h₂ : (Y:ℝ) ≤ (k:ℝ)*m+m := by exact_mod_cast h.2
  rw [show (84:ℝ)*d^2=(m:ℝ) by unfold m; push_cast; rfl]
  change |(k:ℝ) - (Y:ℝ)/m| ≤ 1
  rw [abs_le, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hm,
      sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add, le_div_iff₀ hm]
  constructor <;> linarith

#print axioms residue
end Density
