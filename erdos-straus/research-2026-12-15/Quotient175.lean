import Mathlib.Tactic.Ring

namespace Quotient175

/-- Erdős–Straus on one progression, in exact cross-multiplied form. -/
theorem progression (p : ℕ) (hp : p % 72800 = 54321) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4*x*y*z = p*(x*y+x*z+y*z) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = 54321 + 72800*n := ⟨p/72800, by omega⟩
  let t := 131 + 175*n
  let m := (311 + 416*n)*t
  have ht : 0 < t := by unfold t; omega
  have hm : 0 < m := Nat.mul_pos (by omega) ht
  refine ⟨104*t, 104*m, (54321+72800*n)*m, Nat.mul_pos (by decide) ht,
    Nat.mul_pos (by decide) hm, Nat.mul_pos (by omega) hm, ?_⟩
  unfold m t
  ring

#check progression
#print axioms progression

def Solved (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4*x*y*z = p*(x*y+x*z+y*z)

/-- Three lifts modulo 25 under the common congruences of the eleven starts. -/
theorem three_lifts (p : ℕ) (h₁ : p % 416 = 241) (h₂ : p % 7 = 1)
    (h₃ : p % 3 = 1) (hv : p % 25 = 6 ∨ p % 25 = 11 ∨ p % 25 = 21) :
    Solved p := by
  have decomp (m r : ℕ) (h : p % m = r) : ∃ i, p = r+m*i := by
    exact ⟨p/m, by rw [← h, Nat.mod_add_div]⟩
  obtain ⟨i,hi⟩ := decomp _ _ h₁
  obtain ⟨j,hj⟩ := decomp _ _ h₂
  obtain ⟨k,hk⟩ := decomp _ _ h₃
  clear h₁ h₂ h₃
  rcases hv with h | h | h <;> obtain ⟨l,hl⟩ := decomp _ _ h <;> clear h decomp
  · let u := 229*i + j + 16*l + 2*k
    have key : p + 218400*(2*p) = 68881 + 218400*(137+u) := by
      calc
        _ = 120225*p + 31200*p + 139776*p + 145600*p := by ring
        _ = 120225*(241+416*i) + 31200*(1+7*j) + 139776*(6+25*l) + 145600*(1+3*k) := by
          rw [← hi, ← hj, ← hl, ← hk]
        _ = _ := by unfold u; ring
    clear hi hj hk hl
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = 68881 + 218400*n :=
      ⟨137+u-2*p, by omega⟩
    clear key
    let d := 53 + 168*n
    have hd : 0 < d := by unfold d; omega
    refine ⟨325*d, 50*(68881+218400*n)*d, 26*(68881+218400*n)*d,
      Nat.mul_pos (by decide) hd, Nat.mul_pos (by omega) hd, Nat.mul_pos (by omega) hd, ?_⟩
    unfold d
    ring
  · let u := 229*i + j + 16*l + 2*k
    have key : p + 218400*(2*p) = 112561 + 218400*(140+u) := by
      calc
        _ = 120225*p + 31200*p + 139776*p + 145600*p := by ring
        _ = 120225*(241+416*i) + 31200*(1+7*j) + 139776*(11+25*l) + 145600*(1+3*k) := by
          rw [← hi, ← hj, ← hl, ← hk]
        _ = _ := by unfold u; ring
    clear hi hj hk hl
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = 112561 + 218400*n :=
      ⟨140+u-2*p, by omega⟩
    clear key
    let d := 563 + 1092*n
    let b := 5773 + 11200*n
    have hd : 0 < d := by unfold d; omega
    have hb : 0 < b := by unfold b; omega
    refine ⟨(112561+218400*n)*2*b*d, 50*d, 25*b*d,
      Nat.mul_pos (Nat.mul_pos (by omega) hb) hd, Nat.mul_pos (by decide) hd,
      Nat.mul_pos (Nat.mul_pos (by decide) hb) hd, ?_⟩
    unfold b d
    ring
  · let v := 271*i + 3*j + 23*l
    have key : p + 72800*(2*p) = 54321 + 72800*(176+v) := by
      calc
        _ = 47425*p + 31200*p + 66976*p := by ring
        _ = 47425*(241+416*i) + 31200*(1+7*j) + 66976*(21+25*l) := by
          rw [← hi, ← hj, ← hl]
        _ = _ := by unfold v; ring
    clear hi hj hk hl
    have eq : p = 54321 + 72800*(176+v-2*p) := by omega
    apply progression
    rw [eq, Nat.add_mul_mod_self_left]

#check three_lifts
#print axioms three_lifts
end Quotient175
