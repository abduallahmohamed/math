import NoWhole
import Seed
open scoped NumberTheorySymbols
namespace Multiple
namespace Valley

variable {a b c d k y p v : ℕ}

def Guard (a b : ℕ) : Prop :=
  (a%4=0 ∧ b%4=3) ∨ (a%4=3 ∧ b%4=0) ∨ (a%4=3 ∧ b%4=3)

def Pair (c k y a b : ℕ) : Prop :=
  (a+b+c)^2+4*y=k*y*a*b ∧ (k*y%4=1 → Guard a b)

theorem swap (h : Pair c k y a b) : Pair c k y b a := by
  unfold Pair Guard at *
  rw [add_comm b a,mul_right_comm (k*y) b a]
  tauto

theorem flip (h : Pair c k y a b) (cp : c%8=5) (ap : 0<a) :
    ∃ d, 0<d ∧ Pair c k y a d ∧ b+d+2*(a+c)=k*y*a := by
  have eq := h.1
  have high : b+2*(a+c)<k*y*a := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_right b bad]
  let d := k*y*a-(b+2*(a+c))
  have sum : b+d+2*(a+c)=k*y*a := by unfold d; omega
  refine ⟨d,by omega,⟨?_,?_⟩,sum⟩
  · nlinarith [congrArg (b*·) sum,congrArg (d*·) sum]
  · intro r
    have e : k*y*a%4=a%4 := by rw [Nat.mul_mod,r,one_mul,Nat.mod_mod]
    have f := h.2 r
    unfold Guard at *
    omega

theorem bottom (h : Pair c k y a b) (cp : c%8=5) (ap : 0<a) (bp : 0<b) :
    ∃ x z, 0<x ∧ x≤z ∧ Pair c k y x z ∧ 2*(x+z+c)≤k*y*x := by
  classical
  have ex : ∃ i, 0 < i ∧ ∃ j, 0 < j ∧ Pair c k y i j := ⟨a,ap,b,bp,h⟩
  let i := Nat.find ex
  obtain ⟨ip,j,jp,g⟩ := Nat.find_spec ex
  change 0 < i at ip
  change Pair c k y i j at g
  have ij : i≤j := Nat.find_min' ex ⟨jp,i,ip,swap g⟩
  obtain ⟨l,lp,r,sum⟩ := flip g cp ip
  have il : i≤l := Nat.find_min' ex ⟨lp,i,ip,swap r⟩
  rcases le_total j l with h'|h'
  · exact ⟨i,j,ip,ij,g,by omega⟩
  exact ⟨i,l,ip,il,r,by omega⟩

theorem split (yp : 0<y) (ap : 0<a) (h : Pair c k y a b) :
    ∃ t u w, 0<t ∧ 0<u ∧ 0<w ∧ y=t*u^2 ∧ a+b+c=t*u*w ∧ k*a*b=t*w^2+4 := by
  obtain ⟨u,w,co,ey,ez⟩ := Nat.exists_coprime y (a+b+c)
  let g := y.gcd (a+b+c)
  change y=u*g at ey
  change a+b+c=w*g at ez
  have up : 0<u := Nat.pos_of_mul_pos_right (ey ▸ yp : 0<u*g)
  have gp : 0<g := Nat.pos_of_mul_pos_left (ey ▸ yp : 0<u*g)
  have wp : 0<w := Nat.pos_of_mul_pos_right (show 0<w*g by omega)
  have e : w^2*g+4*u=k*a*b*u := by
    apply Nat.eq_of_mul_eq_mul_right gp
    have f := h.1
    rw [ez,ey] at f
    nlinarith
  have dv : u ∣ w^2*g := (Nat.dvd_add_left (dvd_mul_left u 4)).mp
    (by rw [e]; exact dvd_mul_left u _)
  obtain ⟨t,ht⟩ := (co.pow_right 2).dvd_of_dvd_mul_left dv
  have tp := Nat.pos_of_mul_pos_left (show 0<u*t by omega)
  refine ⟨t,u,w,tp,up,wp,?_,?_,?_⟩
  · rw [ey,ht]; ring
  · rw [ez,ht]; ring
  · apply Nat.eq_of_mul_eq_mul_right up
    rw [ht] at e
    nlinarith

theorem smallSigns {t u : ℕ} (pp : p%24=1) (lv : Offset.Least p v)
    (neg : J((y:ℤ) | p) = -1) (ey : y=t*u^2) (tp : 0<t) :
    5≤v ∧ v≠8 ∧ v≠9 ∧ v≤t ∧ (t%2=0 → 2*v≤t) := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have two : J(((2:ℕ):ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right' 2 op,show p%(4*2)=1 by omega]
    norm_num
  have sign : J((t:ℤ) | p) = -1 := by
    rw [ey,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left] at neg
    have un : J((u:ℤ)^2 | p) ≠ 0 := by intro h; rw [h,mul_zero] at neg; omega
    have nz : J((u:ℤ) | p) ≠ 0 := by
      intro e
      rw [jacobiSym.pow_left,e] at un
      norm_num at un
    have sq := jacobiSym.sq_one' (show (u:ℤ).gcd p=1 by
      by_contra bad
      exact nz (jacobiSym.eq_zero_iff.mpr ⟨by omega,bad⟩))
    rwa [sq,mul_one] at neg
  have ok := allowed pp lv.2.2.1
  unfold Allowed at ok
  refine ⟨ok.1,ok.2.1,ok.2.2.1,lv.2.2.2 _ tp sign,?_⟩
  intro ht
  obtain ⟨i,hi⟩ := (show 2 ∣ t by omega)
  rw [hi,Nat.cast_mul,jacobiSym.mul_left,two,one_mul] at sign
  have := lv.2.2.2 _ (by omega : 0 < i) sign
  omega

#print axioms swap
#print axioms flip
#print axioms bottom
#print axioms split
#print axioms smallSigns
end Valley
end Multiple
