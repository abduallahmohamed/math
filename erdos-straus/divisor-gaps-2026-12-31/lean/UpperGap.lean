import WindowOrbit
import Mathlib.Data.Nat.Squarefree

/-! Upper side of the divisor gap. All variables are natural numbers.
The conic is written in expanded form to avoid truncated subtraction. -/

namespace UpperGap
open Multiple.Valley
variable {a b B k y u w t K S : ℕ}

def Pair (B k y a b : ℕ) : Prop :=
  (a+b)^2+B^2+4*y=k*y*a*b+2*B*(a+b) ∧ (k*y%4=1 → Guard a b)

theorem swap (h : Pair B k y a b) : Pair B k y b a := by
  unfold Pair Guard at *
  rw [add_comm b a,mul_right_comm (k*y) b a]
  tauto

theorem flip (h : Pair B k y a b) (bp : B%8=3) (yp : 0<y) :
    ∃ d, 0<d ∧ Pair B k y a d ∧ b+d+2*a=k*y*a+2*B := by
  have eq := h.1
  have high : b+2*a<k*y*a+2*B := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_right b bad, sq_nonneg ((a:ℤ)-B)]
  let d := k*y*a+2*B-(b+2*a)
  have sum : b+d+2*a=k*y*a+2*B := by unfold d; omega
  refine ⟨d,by omega,⟨?_,?_⟩,sum⟩
  · nlinarith [congrArg (b*·) sum,congrArg (d*·) sum]
  · intro r
    have e : k*y*a%4=a%4 := by rw [Nat.mul_mod,r,one_mul,Nat.mod_mod]
    have f := h.2 r
    unfold Guard at *
    omega

theorem bottom (h : Pair B k y a b) (cp : B%8=3) (ap : 0<a) (bp : 0<b) (yp : 0<y) :
    ∃ x z, 0<x ∧ x≤z ∧ Pair B k y x z ∧ 2*(x+z)≤k*y*x+2*B := by
  classical
  have ex : ∃ i, 0 < i ∧ ∃ j, 0 < j ∧ Pair B k y i j := ⟨a,ap,b,bp,h⟩
  let i := Nat.find ex
  obtain ⟨ip,j,jp,g⟩ := Nat.find_spec ex
  change 0 < i at ip
  change Pair B k y i j at g
  have ij : i≤j := Nat.find_min' ex ⟨jp,i,ip,swap g⟩
  obtain ⟨l,lp,r,sum⟩ := flip g cp yp
  have il : i≤l := Nat.find_min' ex ⟨lp,i,ip,swap r⟩
  rcases le_total j l with h'|h'
  · exact ⟨i,j,ip,ij,g,by omega⟩
  exact ⟨i,l,ip,il,r,by omega⟩

theorem split (ts : Squarefree t) (tp : 0<t) (up : 0<u)
    (ey : y=t*u^2) (sp : 0<S) (e : S^2+4*y=k*y*a*b) :
    ∃ w, 0<w ∧ S=t*u*w ∧ k*a*b=t*w^2+4 := by
  rw [ey] at e
  have div : t*u^2 ∣ S^2 := (Nat.dvd_add_left (dvd_mul_left _ 4)).mp
    (by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ k) a) b)
  obtain ⟨h,hh⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    ((dvd_mul_left (u^2) t).trans div)
  rw [hh] at e
  have eq : h^2+4*t=k*t*a*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<u^2 by positivity)
    nlinarith only [e]
  have d : t ∣ h^2 := (Nat.dvd_add_left (dvd_mul_left _ 4)).mp
    (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ k) a) b)
  obtain ⟨w,hw⟩ := (ts.dvd_pow_iff_dvd (by decide : 2≠0)).mp d
  rw [hw] at eq hh
  refine ⟨w,?_,by rw [hh]; ring,?_⟩
  · by_contra! bad
    rw [show w=0 by omega,mul_zero,mul_zero] at hh
    omega
  · apply Nat.eq_of_mul_eq_mul_left tp
    nlinarith only [eq]

theorem noPositive (kp : 0<k) (up : 0<u) (wp : 0<w) (ab : a≤b)
    (prod : k*a*b=t*w^2+4) (sum : a+b=t*u*w+B) (lo : 2*w≤k*a*u)
    (lower : 5≤t) (bl : 3≤B) : False := by
  have h : a*b≤t*w^2+4 := by
    rw [← prod,mul_assoc]
    exact Nat.le_mul_of_pos_left _ kp
  have hb : b*(2*w)≤(t*w^2+4)*u := by
    rw [← prod]
    nlinarith only [Nat.mul_le_mul_left b lo]
  have d := cap ab h hb
  have e : u^2+w^2 ≤ (u*w)^2+1 := by
    have us : 1≤u^2 := by nlinarith
    have ws : 1≤w^2 := by nlinarith
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le us
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ws
    rw [mul_pow,hi,hj]; nlinarith
  have uw : 1≤u*w := Nat.mul_pos up wp
  nlinarith only [e,d,congrArg (fun x => 2*(u*w)*x) sum,uw,
    Nat.mul_le_mul_right ((u*w)^2) lower,Nat.mul_le_mul_right (u*w) bl,
    Nat.mul_le_mul_right (u*w) uw]

theorem strict (ko : K%2=1) (kl : 5≤K) (et : t=K ∨ t=2*K) (up : 0<u)
    (wp : 0<w) (ap : 0<a) (ab : a≤b) (ey : y=t*u^2)
    (prod : k*a*b=t*w^2+4) (sum : B=a+b+t*u*w)
    (gd : k*y%4=1 → Guard a b) : K+4≤B := by
  by_contra! bad
  have tl : K≤t := by omega
  have uw : 1≤u*w := Nat.mul_pos up wp
  rw [mul_assoc t u w] at sum
  have one : u*w=1 := by
    by_contra! ne
    have := Nat.mul_le_mul_left t (show 2≤u*w by omega)
    omega
  have eu : u=1 := by have := Nat.le_mul_of_pos_right u wp; omega
  have ew : w=1 := by have := Nat.le_mul_of_pos_left w up; omega
  rw [one,mul_one] at sum
  have tk : t=K := by omega
  rw [ew,one_pow,mul_one,tk] at prod
  rw [eu,one_pow,mul_one,tk] at ey
  have ea : a=1 := by omega
  rw [ea,mul_one] at prod
  have eb : b=1 := by
    by_contra! ne
    rw [show b=2 by omega] at prod
    omega
  rw [eb,mul_one] at prod
  have gm : k*y%4=1 := by
    rw [Nat.mul_mod,ey,prod]
    rcases (show K%4=1 ∨ K%4=3 by omega) with h|h <;>
      rw [show (K+4)%4=K%4 by omega,h]
  have := gd gm
  unfold Guard at this
  omega

theorem kernelGap {p f F s y R B K : ℕ} (pp : p%24=1) (fm : f%4=3)
    (sm : s%4=3) (row : Multiple.Row p f F s y) (div : R ∣ s)
    (offset : p+B=4*R) (_bp : 0<B) (ko : K%2=1) (ks : Squarefree K)
    (kl : 5≤K) (ky : ∃ u, 0<u ∧ (y=K*u^2 ∨ y=2*K*u^2)) : K+4≤B := by
  obtain ⟨k,hk⟩ := div
  have oz : R%2=1 ∧ k%2=1 := by
    have os : s%2=1 := by omega
    rw [hk,Nat.mul_mod] at os
    rcases (show R%2=0 ∨ R%2=1 by omega) with hr|hr <;>
      rw [hr] at os <;> omega
  have bm : B%8=3 := by omega
  have init : Pair B k y (4*R) f := by
    refine ⟨?_,fun _ => Or.inl ⟨by omega,fm⟩⟩
    have h := row.base
    rw [hk] at h
    rw [←offset]
    nlinarith only [h,congrArg (fun i => k*y*i*f) offset]
  obtain ⟨u,up,hy⟩ := ky
  obtain ⟨t,et,ts,ey⟩ : ∃ t, (t=K ∨ t=2*K) ∧ Squarefree t ∧ y=t*u^2 := by
    rcases hy with h|h
    · exact ⟨K,Or.inl rfl,ks,h⟩
    exact ⟨2*K,Or.inr rfl,(Nat.squarefree_mul (Nat.coprime_two_left.mpr
      (Nat.odd_iff.mpr ko))).mpr ⟨Nat.squarefree_two,ks⟩,h⟩
  have tp : 0<t := by omega
  have yp : 0<y := by rw [ey]; positivity
  obtain ⟨a,b,ap,ab,g,d⟩ := bottom init bm (by omega) (by omega) yp
  have eq := g.1
  rcases lt_trichotomy (a+b) B with h|h|h
  · obtain ⟨S,hs⟩ := Nat.exists_eq_add_of_le h.le
    rw [hs] at eq
    have e : S^2+4*y=k*y*a*b := by nlinarith only [eq]
    obtain ⟨w,wp,sw,prod⟩ := split ts tp up ey (by omega) e
    exact strict ko kl et up wp ap ab ey prod (by rw [hs,sw]) g.2
  · rw [h] at eq
    have prod : k*a*b=4 := by
      apply Nat.eq_of_mul_eq_mul_left yp
      nlinarith only [eq]
    have low := Nat.le_mul_of_pos_left (a*b) (show 0<k by omega)
    rw [←mul_assoc,prod] at low
    have := Nat.le_mul_of_pos_left b ap
    rw [show a=1 by omega,show b=2 by omega,mul_one] at prod
    omega
  · obtain ⟨S,hs⟩ := Nat.exists_eq_add_of_le h.le
    rw [hs] at eq
    have e : S^2+4*y=k*y*a*b := by nlinarith only [eq]
    obtain ⟨w,wp,sw,prod⟩ := split ts tp up ey (by omega) e
    have lo : 2*w≤k*a*u := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos tp up)
      rw [ey,hs,sw] at d
      nlinarith only [d]
    exact (noPositive (by omega) up wp ab prod (by rw [hs,sw,add_comm]) lo
      (by omega) (by omega)).elim

#print axioms kernelGap
end UpperGap
