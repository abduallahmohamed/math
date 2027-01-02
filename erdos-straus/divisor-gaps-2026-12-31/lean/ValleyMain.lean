import ValleyBound
open scoped NumberTheorySymbols
namespace Multiple.Valley
variable {a b c t v k p y s n m z R : ℕ}

set_option maxHeartbeats 2000000 in
theorem residueTable : ∀ x ∈ Finset.range 8, ∀ y ∈ Finset.range 8, ∀ j ∈ Finset.range 8,
    (x+y+5+4)%8=j*x*y%8 → (x+y+5)%2=1 →
    (j*(x+y+5)%4=1 → (x%4=3 ∨ y%4=3)) → j=7 := by decide +kernel

theorem seven (cp : c%8=5) (odd : t%2=1)
    (prod : k*a*b=t+4) (sum : a+b+c=t) (guard : k*t%4=1 → Guard a b) :
    k%8=7 := by
  apply residueTable (a%8) (Finset.mem_range.mpr (by omega))
    (b%8) (Finset.mem_range.mpr (by omega)) (k%8) (Finset.mem_range.mpr (by omega))
  · have z := congrArg (·%8) prod
    rw [Nat.mul_mod, Nat.mul_mod k a, Nat.mod_mul_mod] at z
    omega
  · omega
  · intro h
    have eq : k*t%4=1 := by
      rw [Nat.mul_mod] at h ⊢
      rwa [show k%4=k%8%4 by omega,
        show t%4=(a%8+b%8+5)%4 by omega]
    have := guard eq
    unfold Guard at this
    omega

def Outcome (c v k y : ℕ) : Prop :=
  14*v≤15*c+31 ∨ (k=7 ∧ y%84=17 ∧ v≤y ∧ 7*c+11=6*y)

theorem modThree (pp : p%24=1) (off : 4*R+c=p) (init : Pair c k y (4*R) a) :
    c%3=1 → y%3≠1 := by
  intro cm ym
  have eq := congrArg (·%3) init.1
  rw [Nat.mul_right_comm (k*y),Nat.mul_mod (k*y*a),show 4*R%3=0 by omega,
    mul_zero,Nat.zero_mod] at eq
  have norm : (4*R+a+c)^2%3≤1 := by
    rw [sq,Nat.mul_mod]
    generalize (4*R+a+c)%3 = u
    have l : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
    rw [Nat.mul_mod u u]
    rcases l with h|h|h <;> norm_num [h]
  omega

theorem once (ap : 0<a) (ab : a≤b) (cp : c%8=5)
    (vt : v≤t) (even : t%2=0 → 2*v≤t)
    (vo : v%2=1) (ns : v≠25) (three : t%3=0 → 3*v≤t) (orbit : c%3=1 → t%3≠1)
    (prod : k*a*b=t+4) (sum : a+b+c=t) (guard : k*t%4=1 → Guard a b)
    (bd : t≤2*c+8) : Outcome c v k t := by
  by_cases e : t%2=0
  · left
    have := even e
    by_contra! bad
    have small : c=5 ∨ c=13 ∨ c=21 := by omega
    rcases small with h|h|h
    · omega
    · have := orbit (by omega)
      omega
    · omega
  have kk := seven cp (by omega : t%2=1) prod sum guard
  have low : 7*(a*b)≤t+4 := by
    rw [← prod,mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  by_cases a1 : a=1
  · rw [a1,mul_one] at prod
    by_cases is7 : k=7
    · rw [is7] at prod
      have tr := orbit (by omega)
      by_cases zero : t%3=0
      · have := three zero
        left; omega
      right
      refine ⟨is7,?_,vt,by omega⟩
      omega
    have big := Nat.mul_le_mul_right b (show 15≤k by omega)
    left; omega
  have a3 : 3≤a := by
    by_contra! bad
    rw [show a=2 by omega] at prod
    have tmp : t+4=2*(k*b) := by rw [← prod]; ring
    omega
  have big : 9≤a*b := Nat.mul_le_mul a3 (a3.trans ab)
  have lin : 3*(a+b)≤a*b+9 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le a3
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (a3.trans ab)
    rw [hi,hj]; nlinarith
  left; omega

theorem bound (ap : 0<a) (ab : a≤b) (cp : c%8=5) (kp : k%2=1)
    (pp : p%24=1) (lv : Offset.Least p v) (neg : J((y:ℤ) | p) = -1)
    (g : Pair c k y a b) (d : 2*(a+b+c)≤k*y*a)
    (orbit : c%3=1 → y%3≠1) : Outcome c v k y := by
  have yp := (allowed pp neg).1
  obtain ⟨t,u,w,tp,up,wp,ey,sum,prod⟩ := split (by omega) ap g
  obtain ⟨_,ne,ne',vt,even⟩ := smallSigns pp lv neg ey tp
  have lo : 2*w≤k*a*u := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos tp up)
    rw [ey,sum] at d
    nlinarith only [d]
  have h := mass (by omega : 0<k) up wp ab prod sum lo (rfl : u*w=u*w)
  have mp := Nat.mul_pos up wp
  rcases (show u*w=1 ∨ u*w=2 ∨ 3≤u*w by omega) with hm|hm|hm
  · have hu := Nat.le_mul_of_pos_right u wp
    have hw := Nat.le_mul_of_pos_left w up
    obtain ⟨rfl,rfl⟩ := (show u=1 ∧ w=1 by omega)
    have gg := g.2
    rw [ey] at gg
    norm_num at h prod sum gg
    norm_num at ey
    subst y
    have op : Odd p := Nat.odd_iff.mpr (by omega)
    have three : t%3=0 → 3*v≤t := by
      intro z
      obtain ⟨i,hi⟩ := (show 3 ∣ t by omega)
      have sym : J(((3:ℕ):ℤ) | p) = 1 := by
        rw [jacobiSym.mod_right' 3 op,show p%(4*3)=1 by omega]
        norm_num
      rw [hi,Nat.cast_mul,jacobiSym.mul_left,sym,one_mul] at neg
      have := lv.2.2.2 i (by omega) neg
      omega
    have vo : v%2=1 := by
      obtain ⟨vp,_,_,_,v2⟩ := smallSigns pp lv lv.2.2.1
        (show v=v*1^2 by ring) (by have := lv.1; omega)
      by_contra bad
      have := v2 (by omega)
      omega
    have ns := (allowed pp lv.2.2.1).2.2.2.2.2
    exact once ap ab cp vt even vo ns three orbit prod sum gg h
  · rw [hm] at h
    exact Or.inl (twice kp ap ab cp vt even ne ne' prod sum lo hm.symm up wp h)
  exact Or.inl (largeMass vt cp hm h)

theorem dichotomy (hp : p.Prime) (pp : p%24=1) (lv : Offset.Least p v)
    (np : 0<n) (mp : 0<m) (zp : 0<z) (le : n≤m)
    (cn : ¬ p ∣ n) (cm : ¬ p ∣ m)
    (eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)))
    (line : 4*z=p*s+1) (div : R ∣ s) (offset : 4*R+c=p) :
    14*v≤15*c+31 ∨ (s=7*R ∧ ∃ y, n*m=z*y ∧ y%84=17 ∧ v≤y ∧ 7*c+11=6*y) := by
  obtain ⟨y,q,hq,nm,_,row⟩ := ofTriple hp (by omega) np mp zp le cn cm eq
  have same : q=s := Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  subst q
  have sm : s%4=3 := by
    have t : (p*s+1)%4=0 := by rw [← line,Nat.mul_mod]; simp
    rw [Nat.add_mod,Nat.mul_mod,show p%4=1 by omega] at t
    omega
  have fp := row.fp
  have neg := negative hp (by omega) cn (by omega) sm row
  obtain ⟨k,hk⟩ := div
  have oz : R%2=1 ∧ k%2=1 := by
    have os : s%2=1 := by omega
    rw [hk,Nat.mul_mod] at os
    rcases (show R%2=0 ∨ R%2=1 by omega) with hr|hr <;>
      rw [hr] at os <;> omega
  have cp : c%8=5 := by omega
  have init : Pair c k y (4*R) (4*n-p) := by
    refine ⟨?_,fun _ => Or.inl ⟨by omega,by omega⟩⟩
    rw [show 4*R+(4*n-p)+c=p+(4*n-p) by omega,row.base,hk]
    ring
  obtain ⟨a,b,ap,ab,g,d⟩ := bottom init cp (by omega) (by omega)
  rcases bound ap ab cp oz.2 pp lv neg g d (modThree pp offset init) with good|⟨ek,ey,e1,e2⟩
  · exact Or.inl good
  · exact Or.inr ⟨by rw [hk,ek,mul_comm],y,nm,ey,e1,e2⟩

theorem fromTriple (hp : p.Prime) (pp : p%24=1) (lv : Offset.Least p v)
    (np : 0<n) (mp : 0<m) (zp : 0<z) (le : n≤m)
    (cn : ¬ p ∣ n) (cm : ¬ p ∣ m)
    (eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)))
    (line : 4*z=p*s+1) (div : R ∣ s) (offset : 4*R+c=p) :
    6*v≤7*c+11 ∧ (6*v=7*c+11 → s=7*R ∧ n*m=z*v ∧ v%84=17) := by
  rcases dichotomy hp pp lv np mp zp le cn cm eq line div offset with h|⟨hs,y,nm,ym,vy,ey⟩
  · have sm : s%4=3 := by
      have t : (p*s+1)%4=0 := by rw [← line,Nat.mul_mod]; simp
      rw [Nat.add_mod,Nat.mul_mod,show p%4=1 by omega] at t
      omega
    obtain ⟨k,hk⟩ := div
    have os : s%2=1 := by omega
    rw [hk,Nat.mul_mod] at os
    have rp : R%2=1 := by
      by_contra bad
      rw [show R%2=0 by omega] at os
      omega
    have cp : c%8=5 := by omega
    omega
  exact ⟨by omega,fun h => ⟨hs,by rw [show v=y by omega,nm],by omega⟩⟩

#check dichotomy
#check fromTriple
#print axioms residueTable
#print axioms seven
#print axioms modThree
#print axioms once
#print axioms bound
#print axioms dichotomy
#print axioms fromTriple
end Multiple.Valley
