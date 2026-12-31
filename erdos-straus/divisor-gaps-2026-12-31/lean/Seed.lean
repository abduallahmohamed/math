import Offset
open scoped NumberTheorySymbols
namespace Offset
variable {p v r : ℕ}

def Least (p v : ℕ) : Prop := 1 < v ∧ v < p ∧ J((v:ℤ) | p) = -1 ∧
    ∀ z : ℕ, 0 < z → J((z:ℤ) | p) = -1 → v ≤ z

theorem existsLeast (hp : p.Prime) (pp : p%4=1) : ∃ v, Least p v := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  have first : ∃ z : ℕ, J((z:ℤ) | p) = -1 := by
    refine ⟨a.val,?_⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact ha
  let v := Nat.find first
  have neg : J((v:ℤ) | p) = -1 := Nat.find_spec first
  have big : 1 < v := by
    by_contra! small
    rcases (show v=0 ∨ v=1 by omega) with h|h <;> rw [h] at neg <;>
      norm_num [jacobiSym.zero_left hp.one_lt] at neg
  have le : v ≤ a.val := by
    apply Nat.find_min' first
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact ha
  exact ⟨v,big,le.trans_lt a.val_lt,neg,fun _ _ e => Nat.find_min' first e⟩

theorem productSign {x s : ℕ} (e : x*s=p+r) :
    J((x:ℤ) | p)*J((s:ℤ) | p) = J((r:ℤ) | p) := by
  rw [← jacobiSym.mul_left]
  apply jacobiSym.mod_left'
  change (x:ℤ)*s ≡ (r:ℤ) [ZMOD p]
  rw [Int.modEq_iff_dvd,show (x:ℤ)*s=(p:ℤ)+r by exact_mod_cast e]
  exact ⟨-1,by ring⟩

theorem seed (pp : p%24=1) (lv : Least p v) :
    ∃ r x : ℕ, 0 < r ∧ (r=v ∨ r=2*v) ∧ Eligible p r x 3 := by
  obtain ⟨big,_,neg,lo⟩ := lv
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have t : J(((3:ℕ):ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right' 3 op,show p%(4*3)=1 by omega]
    norm_num
  have u : J(((2:ℕ):ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right' 2 op,show p%(4*2)=1 by omega]
    norm_num
  have nv : ¬3 ∣ v := by
    rintro ⟨w,hw⟩
    rw [hw,Nat.cast_mul,jacobiSym.mul_left,t,one_mul] at neg
    have := lo w (by omega) neg
    omega
  have pick : ∃ r : ℕ, (r=v ∨ r=2*v) ∧ 3 ∣ p+r ∧ J((r:ℤ) | p) = -1 := by
    by_cases z : 3 ∣ p+v
    · exact ⟨v,Or.inl rfl,z,neg⟩
    have dv : 3 ∣ p+2*v := by
      rcases (show v%3=1 ∨ v%3=2 by omega) with h|h <;> omega
    refine ⟨2*v,Or.inr rfl,dv,?_⟩
    rw [Nat.cast_mul,jacobiSym.mul_left,u,one_mul,neg]
  obtain ⟨r,h,⟨x,hx⟩,j⟩ := pick
  have e : x*3=p+r := by omega
  have a := productSign e
  rw [t,mul_one,j] at a
  exact ⟨r,x,by omega,h,e,by decide,a⟩

theorem bounded (hp : p.Prime) (pp : p%24=1) :
    ∃ v r x : ℕ, Least p v ∧ 0 < r ∧ r ≤ 2*v ∧ Eligible p r x 3 := by
  obtain ⟨v,lv⟩ := existsLeast hp (by omega)
  obtain ⟨r,x,rp,h,el⟩ := seed pp lv
  exact ⟨v,r,x,lv,rp,by omega,el⟩

#check bounded
#print axioms existsLeast
#print axioms productSign
#print axioms seed
#print axioms bounded
end Offset

namespace Offset
open scoped NumberTheorySymbols
variable {p v r : ℕ}

theorem below (hp : p.Prime) (lv : Least p v) (rp : 0 < r) (small : r < v) :
    J((r:ℤ) | p) = 1 := by
  have cop : p.Coprime r := hp.coprime_iff_not_dvd.mpr (fun h =>
    Nat.not_le_of_lt (small.trans lv.2.1) (Nat.le_of_dvd rp h))
  rcases jacobiSym.eq_one_or_neg_one (show (r:ℤ).gcd p = 1 by
    rw [Int.gcd_natCast_natCast]; exact cop.symm) with h|h
  · exact h
  exact False.elim (Nat.not_le_of_lt small (lv.2.2.2 r rp h))

/-- At the next multiple of v, the cofactor is negative. A single divisor
congruent to 3 mod 4 in the cofactor suffices when v is 1 mod 4. -/
theorem nextMultiple (hp : p.Prime) (lv : Least p v)
    {b : ℕ} (rp : 0 < r) (small : r < v) (e : b*v=p+r)
    (good : v%4=3 ∨ (v%4=1 ∧ ∃ d, d ∣ b ∧ d%4=3)) :
    ∃ x s, Eligible p r x s := by
  have h := productSign e
  rw [below hp lv rp small,lv.2.2.1,mul_neg_one] at h
  rcases good with g|⟨g,d,⟨u,hu⟩,dm⟩
  · exact ⟨b,v,e,g,by omega⟩
  rw [hu] at e h
  rw [Nat.cast_mul,jacobiSym.mul_left] at h
  have alt : J((u:ℤ) | p) = -1 ∨ J((u:ℤ) | p) = 1 := by
    have one : J((u:ℤ) | p) ∣ (-1:ℤ) :=
      ⟨J((d:ℤ) | p), by rw [mul_comm]; omega⟩
    have z := Int.natAbs_dvd_natAbs.mpr one
    have le := Nat.le_of_dvd (by decide : 0 < Int.natAbs (-1)) z
    have ne : J((u:ℤ) | p) ≠ 0 := by intro f; rw [f,mul_zero] at h; omega
    omega
  rcases alt with z|z
  · refine ⟨u,d*v,by rw [← e]; ring,?_,z⟩
    rw [Nat.mul_mod,dm,g]
  refine ⟨u*v,d,by rw [← e]; ring,dm,?_⟩
  rw [Nat.cast_mul,jacobiSym.mul_left,z,one_mul,lv.2.2.1]

theorem early (hp : p.Prime) (lv : Least p v) (good : v%4=3 ∨
    (v%4=1 ∧ ∃ d, d ∣ p/v+1 ∧ d%4=3)) :
    ∃ r x s, 0 < r ∧ r < v ∧ Eligible p r x s := by
  have vp := lv.1
  have nd : ¬ v ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd v h with a|a
    · omega
    have := lv.2.1
    omega
  let r := v-p%v
  have b := Nat.mod_lt p (by omega : 0 < v)
  have nz : p%v ≠ 0 := fun h => nd (Nat.dvd_iff_mod_eq_zero.mpr h)
  have rp : 0 < r := by unfold r; omega
  have small : r < v := by unfold r; omega
  have e : (p/v+1)*v=p+r := by
    rw [add_mul,one_mul,mul_comm (p/v)]
    unfold r
    have := Nat.mod_add_div p v
    omega
  obtain ⟨x,s,h⟩ := nextMultiple hp lv rp small e good
  exact ⟨r,x,s,rp,small,h⟩

#check early
#print axioms below
#print axioms nextMultiple
#print axioms early
end Offset
