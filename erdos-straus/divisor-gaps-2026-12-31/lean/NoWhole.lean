import Trio
namespace Multiple
variable {p f F s y k n m z : ℕ}

theorem Row.base (h : Row p f F s y) : (p+f)^2+4*y=4*y*s*f := by
  have u := Nat.mul_le_mul h.fp h.sp
  have t := congrArg (4*y*·) (Nat.sub_add_cancel (by omega : 1 ≤ f*s))
  nlinarith [h.square]

theorem noHalf (h : Row p f F s y) (ok : Allowed y) (pp : p%24=1)
    (sm : s%4=3) : ¬ (p+1)/2 ∣ s := by
  rintro ⟨k,hk⟩
  have km : k%4=3 := by
    rw [hk,Nat.mul_mod,show ((p+1)/2)%4=1 by omega] at sm
    omega
  have ky := Nat.mul_le_mul_right y (show 3≤k by omega)
  have yp := ok.1
  have e : 2*s=(p+1)*k := by rw [hk,← mul_assoc,show 2*((p+1)/2)=p+1 by omega]
  have curve : Curve 1 (4*y) (2*k*y) (p+1) f := by
    unfold Curve
    nlinarith [h.base,congrArg (fun v => 2*y*f*v) e]
  obtain ⟨a,b,d,g⟩ := minimize (by omega) (by have := h.fp; omega) (by omega) curve
  have ap := g.pos
  have lo : 1 ≤ a^2 := by nlinarith
  nlinarith [g.size,Nat.mul_le_mul_right (a^2) ky,Nat.mul_le_mul_right (a^2) yp,
    Nat.mul_le_mul_left y lo]

theorem noPlus (h : Row p f F s y) (ok : Allowed y) (pp : p%24=1)
    (sm : s%4=3) : ¬ (p+3)/4 ∣ s := by
  rintro ⟨k,hk⟩
  have odd : k%2=1 := by
    have a : s%2=1 := by omega
    rw [hk,Nat.mul_mod,show ((p+3)/4)%2=1 by omega] at a
    omega
  have yp := ok.1
  have e : 4*s=(p+3)*k := by rw [hk,← mul_assoc,show 4*((p+3)/4)=p+3 by omega]
  have curve : Curve 3 (4*y) (k*y) (p+3) f := by
    unfold Curve
    nlinarith [h.base,congrArg (fun v => y*f*v) e]
  obtain ⟨a,b,d,g⟩ := minimize (by omega) (by have := h.fp; omega) (by omega) curve
  exact middle g ok odd

theorem noTimes (h : Row p f F s y) (ok : Allowed y) (pp : p%24=1)
    (sm : s%4=3) : ¬ (3*p+1)/4 ∣ s := by
  rintro ⟨k,hk⟩
  have odd : k%2=1 := by
    have a : s%2=1 := by omega
    rw [hk,Nat.mul_mod,show ((3*p+1)/4)%2=1 by omega] at a
    omega
  have yp := ok.1
  have e : 4*s=(3*p+1)*k := by rw [hk,← mul_assoc,show 4*((3*p+1)/4)=3*p+1 by omega]
  have curve : Curve 1 (36*y) (3*k*y) (3*p+1) (3*f) := by
    unfold Curve
    nlinarith [h.base,congrArg (fun v => y*f*v) e]
  obtain ⟨a,b,d,g⟩ := minimize (by omega) (by have := h.fp; omega) (by omega) curve
  exact last g ok odd

theorem noWhole (hp : p.Prime) (pp : p%24=1)
    (np : 0<n) (mp : 0<m) (zp : 0<z) (le : n≤m)
    (cn : ¬ p ∣ n) (cm : ¬ p ∣ m)
    (eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z))) :
    ∃ s, 4*z=p*s+1 ∧ (¬ (p+1)/2 ∣ s) ∧ (¬ (p+3)/4 ∣ s) ∧ (¬ (3*p+1)/4 ∣ s) := by
  obtain ⟨y,s,line,_,_,h⟩ := ofTriple hp (by omega) np mp zp le cn cm eq
  have sm : s%4=3 := by
    have r : (p*s+1)%4=0 := by rw [← line,Nat.mul_mod]; simp
    rw [Nat.add_mod,Nat.mul_mod,show p%4=1 by omega] at r
    omega
  have ok := allowed pp (negative hp (by omega) cn (by have := h.fp; omega) sm h)
  exact ⟨s,line,noHalf h ok pp sm,noPlus h ok pp sm,noTimes h ok pp sm⟩

#check noWhole
#print axioms Row.base
#print axioms noHalf
#print axioms noPlus
#print axioms noTimes
#print axioms noWhole
end Multiple
