import Height

open scoped NumberTheorySymbols

namespace Offset
open Joint
variable {p r x s m : ℕ}

def Eligible (p r x s : ℕ) : Prop :=
  x*s=p+r ∧ s%4=3 ∧ J((x:ℤ) | p) = -1

/-- This is the denominator gap equation for a decomposition of type F2. -/
def Gap (p r x s m : ℕ) : Prop :=
  0 < r ∧ 0 < x ∧ x*s=p+r ∧ s%4=3 ∧ m^2+x=r*(p+r)

theorem solve (hp : 0 < p) (pp : p%4=1) (g : Gap p r x s m) : Sol p := by
  obtain ⟨rp,xp,e,mod4,eq⟩ := g
  have z : 4 ∣ p*s+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,pp,mod4]
  obtain ⟨c,hc⟩ := z
  have cp : 0 < c := by omega
  have h : (p+r)^2 = m^2+4*x*c := by
    nlinarith [congrArg (x*·) hc,congrArg (p*·) e]
  have le : m < p+r := by
    by_contra! ge
    nlinarith [Nat.mul_le_mul ge ge,Nat.mul_pos xp cp]
  have parity : (p+r)%2=m%2 := by
    have same (a : ℕ) : a^2%2=a%2 := by
      rw [sq,Nat.mul_mod]
      rcases (show a%2=0 ∨ a%2=1 by omega) with b|b <;> rw [b]
    rw [← same (p+r),h,Nat.add_mod,same,show 4*x*c%2=0 by
      rw [mul_assoc,Nat.mul_mod]; simp]
    omega
  let u := (p+r-m)/2
  let v := (p+r+m)/2
  have sum : u+v=p+r := by unfold u v; omega
  have diff : u+m=v := by unfold u v; omega
  have prod : u*v=x*c := by
    have hh : (u+v)^2=m^2+4*x*c := by rwa [sum]
    rw [← diff] at hh ⊢
    nlinarith
  have up : 0 < u := by unfold u; omega
  have vp : 0 < v := by omega
  refine ⟨u,v,p*c,up,vp,Nat.mul_pos hp cp,?_⟩
  calc
    _ = p*(4*(u*v)*c) := by ring
    _ = p*(u*v+(u+v)*(p*c)) := by rw [prod,sum,← e]; congr 1; nlinarith [congrArg (x*c*·) hc]
    _ = _ := by ring

/-- A divisor at one offset can construct another offset directly.
No square root or residue sign is needed once the divisibility holds. -/
theorem transfer (hp : 0 < p) (pp : p%4=1) (rp : 0 < r)
    (e : x*s=p+r) (cop : r.Coprime p) (dvd : 4*r ∣ p+s) :
    ∃ R X K L : ℕ, Gap p R X K L ∧ r*K=x+1 ∧ 4*X=r*(p+s) := by
  obtain ⟨b,hb⟩ := dvd
  have bp : 0 < b := by
    by_contra! u
    rw [show b=0 by omega,mul_zero] at hb
    omega
  have xp : 0 < x := by
    by_contra! u
    rw [show x=0 by omega,zero_mul] at e
    omega
  have fact : p*(x+1)+r=4*r*(x*b) := by
    nlinarith [congrArg (x*·) hb]
  have dv : r ∣ p*(x+1) := by
    have a : r ∣ p*(x+1)+r := by rw [fact]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact (Nat.dvd_add_left (dvd_refl r)).mp a
  obtain ⟨K,hK⟩ := cop.dvd_of_dvd_mul_left dv
  have id : p*K+1=4*(x*b) := by
    apply Nat.eq_of_mul_eq_mul_left rp
    rw [hK] at fact
    nlinarith
  have km : K%4=3 := by
    have mod : (p*K+1)%4=0 := by rw [id,Nat.mul_mod]; simp
    rw [Nat.add_mod,Nat.mul_mod,pp] at mod
    omega
  let D := r*b
  let N := x*D
  have dp : 0 < D := Nat.mul_pos rp bp
  have dn : D ≤ N := by unfold N; nlinarith
  have prod : 4*N*D=p*(N+D)+r*D := by
    unfold N D
    nlinarith [congrArg (fun t => t*(r*b)) fact]
  have big : p < N+D := by
    by_contra! small
    have h := Nat.mul_le_mul_right (N+D) small
    nlinarith [Nat.mul_pos rp dp, sq_nonneg ((N:ℤ)-D)]
  refine ⟨N+D-p,r*D,K,N-D,⟨by omega,Nat.mul_pos rp dp,?_,km,?_⟩,hK.symm,?_⟩
  · rw [Nat.add_sub_of_le big.le]
    unfold N
    nlinarith [congrArg (·*D) hK]
  · rw [Nat.add_sub_of_le big.le]
    have a : N-D+D=N := Nat.sub_add_cancel dn
    have f : N+D-p+p=N+D := Nat.sub_add_cancel big.le
    nlinarith [congrArg (fun z => z^2) a,congrArg (·*(N+D)) f]
  unfold D
  rw [hb]
  ring

#check transfer
#print axioms solve
#print axioms transfer
end Offset

namespace Offset
open Joint
variable {p r x s : ℕ}

theorem sign (pp : p%4=1) (el : Eligible p r x s) :
    J((r:ℤ) | s) = J((r:ℤ) | p) := by
  obtain ⟨e,sm,neg⟩ := el
  have os : Odd s := Nat.odd_iff.mpr (by omega)
  have v : (x:ℤ)*s=(p:ℤ)+r := by exact_mod_cast e
  have u : (x:ℤ)*s ≡ (r:ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd,v]
    exact ⟨-1,by ring⟩
  have w : (p:ℤ) ≡ -(r:ℤ) [ZMOD s] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(x:ℤ),by linear_combination v⟩
  have h := jacobiSym.mod_left' u
  rw [jacobiSym.mul_left,neg,← jacobiSym.quadratic_reciprocity_one_mod_four pp os,
    jacobiSym.mod_left' w,jacobiSym.neg _ os,ZMod.χ₄_nat_three_mod_four sm,
    neg_one_mul,neg_one_mul,neg_neg] at h
  exact h

theorem tinySign (res : p%4=1) (rp : 0 < r) (small : r ≤ 3)
    (sm : s%4=3) (h : J((r:ℤ) | s) = J((r:ℤ) | p)) : 4*r ∣ p+s := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have os : Odd s := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right' r os,jacobiSym.mod_right' r op] at h
  rcases (show r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl
  · omega
  · by_contra no
    rcases (show p%(4*2)=1 ∧ s%(4*2)=3 ∨ p%(4*2)=5 ∧ s%(4*2)=7 by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b] at h <;> norm_num at h
  by_contra no
  rcases (show p%(4*3)=1 ∨ p%(4*3)=5 ∨ p%(4*3)=9 by omega) with a|a|a <;>
    rcases (show s%(4*3)=3 ∨ s%(4*3)=7 ∨ s%(4*3)=11 by omega) with b|b|b <;>
    first | omega | rw [a,b] at h; norm_num at h

theorem tiny (res : p%4=1) (rp : 0 < r) (small : r ≤ 3)
    (el : Eligible p r x s) : 4*r ∣ p+s :=
  tinySign res rp small el.2.1 (sign (by omega) el)

theorem firstThree (res : p%4=1) (rp : 0 < r) (small : r ≤ 3)
    (el : Eligible p r x s) : Sol p := by
  obtain ⟨b,hb⟩ := tiny res rp small el
  have row : 4*(r*b)=p+s := by rw [← mul_assoc,← hb]
  have hit : s ∣ r+p := by rw [add_comm,← el.1]; exact dvd_mul_left _ _
  exact split (by omega) (by omega) row (dvd_mul_of_dvd_right (dvd_mul_right r b) p)
    (dvd_mul_right _ _) hit

#check firstThree
#print axioms sign
#print axioms tiny
#print axioms firstThree
end Offset

namespace Offset
open Joint
variable {p r x s : ℕ}

/-- At offset 4r, a different pair works when 4r divides p+s. -/
theorem scaled (hp : 0 < p) (pp : p%4=1)
    (e : x*s=p+4*r) (sm : s%4=3) (dvd : 4*r ∣ p+s) : Sol p := by
  obtain ⟨b,hb⟩ := dvd
  let D := r*b
  have row : 4*D=p+s := by unfold D; rw [← mul_assoc,← hb]
  have dp : 0 < D := by omega
  have xp : 4 ∣ x+1 := by
    have a : (x*s)%4=1 := by omega
    rw [Nat.mul_mod,sm] at a
    omega
  obtain ⟨k,hk⟩ := xp
  have hit : s ∣ D+r := by
    refine ⟨k,?_⟩
    nlinarith [congrArg (s*·) hk]
  exact split hp dp row (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_mul_right r b) p) hit

theorem scaledThree (res : p%4=1) (rp : 0 < r) (small : r ≤ 3)
    (el : Eligible p (4*r) x s) : Sol p := by
  have pp : p%4=1 := by omega
  have h := sign pp el
  have sm := el.2.1
  have os : Odd s := Nat.odd_iff.mpr (by omega)
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.at_four os,
    jacobiSym.mul_left,jacobiSym.at_four op,one_mul,one_mul] at h
  exact scaled (by omega) pp el.1 sm (tinySign res rp small sm h)

#check scaledThree
#print axioms tinySign
#print axioms scaled
#print axioms scaledThree
end Offset
