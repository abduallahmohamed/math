import ValleySeries

open scoped NumberTheorySymbols
namespace Multiple.Valley.PrimeCase

variable {p v y b c n m z s R : ℕ}

/-- A positive nonresidue below twice the least positive nonresidue is prime. -/
theorem prime_of_small (hp : p.Prime) (lv : Offset.Least p v) (yl : 1 < y)
    (ys : y < 2*v) (neg : J((y:ℤ) | p) = -1) : y.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨yl, ?_⟩
  rintro a ha ay ⟨d,eq⟩
  have hd : 2 ≤ d := by
    by_contra h
    rcases (show d = 0 ∨ d = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at eq
      omega
    · rw [h1,mul_one] at eq
      omega
  have av : a < v := by nlinarith [Nat.mul_le_mul_left a hd]
  have dv : d < v := by nlinarith [Nat.mul_le_mul_right d ha]
  rw [eq,Nat.cast_mul,jacobiSym.mul_left,Offset.below hp lv (by omega) av,
    Offset.below hp lv (by omega) dv] at neg
  norm_num at neg

/-- In the short row the two symbols are negatives of one another. -/
theorem opposite (pp : p%4=1) (bm : b%2=1)
    (short : p + 36*b = 49*b^2+4) :
    J(((2*b-1:ℕ):ℤ) | p) = -J((7:ℤ) | p) := by
  let L := 2*b-1
  have lm : L%4=1 := by unfold L; omega
  have ol : Odd L := Nat.odd_iff.mpr (by omega)
  have os : Odd (7:ℕ) := Nat.odd_iff.mpr (by decide)
  have el : (L:ℤ) = 2*(b:ℤ)-1 := by unfold L; omega
  have ep : (p:ℤ)+36*(b:ℤ) = 49*(b:ℤ)^2+4 := by exact_mod_cast short
  have first : (4:ℤ)*p ≡ -7 [ZMOD L] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨23-98*(b:ℤ),?_⟩
    rw [el]
    linear_combination -4*ep
  have second : (L:ℤ) ≡ -2*(p:ℤ) [ZMOD (7:ℕ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨10*(b:ℤ)-14*(b:ℤ)^2-1,?_⟩
    rw [el]
    push_cast
    linear_combination -2*ep
  have h := jacobiSym.mod_left' first
  rw [jacobiSym.mul_left,jacobiSym.at_four ol,one_mul,jacobiSym.neg _ ol,
    ZMod.χ₄_nat_one_mod_four lm,one_mul] at h
  have j : J((-2:ℤ) | 7) = -1 := by
    rw [jacobiSym.at_neg_two os,ZMod.χ₈'_nat_eq_if_mod_eight]
    norm_num
  have r := jacobiSym.quadratic_reciprocity_one_mod_four lm os
  have u := jacobiSym.quadratic_reciprocity_one_mod_four pp os
  norm_num only [Nat.cast_ofNat] at r u
  change J((L:ℤ) | p) = _
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four pp ol,h,← r,
      jacobiSym.mod_left' second,jacobiSym.mul_left,j,u,neg_one_mul]

theorem second_term (ey : 7*b=y+4) (ec : 6*b=c+5) :
    (walk c y 1 b 1).2 = (y+1)^2 := by
  change 7*y*b - (1+2*(b+c)) = (y+1)^2
  apply Nat.sub_eq_of_eq_add
  nlinarith [congrArg (fun t : ℕ => t*y) ey]

/-- The prime exceptional row has prime y and cannot have index two. -/
theorem exceptional (hp : p.Prime) (pp : p%24=1) (lv : Offset.Least p v)
    (bm : b%12=3) (ey : 7*b=y+4) (ec : 6*b=c+5)
    (neg : J((y:ℤ) | p) = -1) (bad : 15*c+31 < 14*v) :
    y.Prime ∧ p+36*b ≠ 49*b^2+4 ∧ p ≠ (y+1)^2+c := by
  have h : p+36*b ≠ 49*b^2+4 := by
    intro short
    have t := opposite (by omega) (by omega) short
    have l := Offset.below (r:=2*b-1) hp lv (by omega) (by omega)
    have u := Offset.below (r:=7) hp lv (by omega) (by omega)
    norm_num only [Nat.cast_ofNat] at u
    rw [l,u] at t
    omega
  refine ⟨prime_of_small hp lv (by omega) (by omega) neg,h,?_⟩
  intro e
  apply h
  nlinarith [congrArg (fun a : ℕ => a^2) ey]

theorem exceptionalFromTriple (hp : p.Prime) (pp : p%24=1) (lv : Offset.Least p v)
    (np : 0<n) (mp : 0<m) (zp : 0<z) (le : n≤m)
    (cn : ¬ p ∣ n) (cm : ¬ p ∣ m)
    (eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)))
    (line : 4*z=p*s+1) (div : R ∣ s) (offset : 4*R+c=p) (bad : 15*c+31 < 14*v) :
    s=7*R ∧ ∃ y b : ℕ, n*m=z*y ∧ y%84=17 ∧ v≤y ∧ b%12=3 ∧ 7*b=y+4 ∧
      6*b=c+5 ∧ y.Prime ∧ p+36*b ≠ 49*b^2+4 ∧ p ≠ (walk c y 1 b 1).2+c := by
  obtain ⟨hs,y,nm,ym,vy,ey⟩ :=
    (dichotomy hp pp lv np mp zp le cn cm eq line div offset).resolve_left (by omega)
  obtain ⟨y',q,hq,nm',_,row⟩ := ofTriple hp (by omega) np mp zp le cn cm eq
  have same : q=s := Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  subst q
  have same' : y'=y := Nat.eq_of_mul_eq_mul_left zp (nm'.symm.trans nm)
  subst y'
  have sm : s%4=3 := by
    have t : (p*s+1)%4=0 := by rw [← line,Nat.mul_mod]; simp
    rw [Nat.add_mod,Nat.mul_mod,show p%4=1 by omega] at t
    omega
  have fp := row.fp
  have neg := negative hp (by omega) cn (by omega) sm row
  let b := (y+4)/7
  have hb : 7*b=y+4 := by unfold b; omega
  have bm : b%12=3 := by omega
  have ec : 6*b=c+5 := by omega
  refine ⟨hs,y,b,nm,ym,vy,bm,hb,ec,?_⟩
  rw [second_term hb ec]
  exact exceptional hp pp lv bm hb ec neg bad

#print axioms prime_of_small
#print axioms opposite
#print axioms second_term
#print axioms exceptional
#print axioms exceptionalFromTriple
end Multiple.Valley.PrimeCase
