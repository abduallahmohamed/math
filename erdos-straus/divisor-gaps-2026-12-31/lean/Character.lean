import Minimum
open scoped NumberTheorySymbols

namespace Multiple
variable {p f F s y n : ℕ}

/-- The ordinary parameter y has negative character, including when f is composite. -/
theorem negative (hp : p.Prime) (pp : p%4=1) (cn : ¬p ∣ n)
    (row : 4*n=p+f) (sm : s%4=3) (h : Row p f F s y) :
    J((y:ℤ) | p) = -1 := by
  have fm : f%4=3 := by omega
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have of' : Odd f := Nat.odd_iff.mpr (by omega)
  have np : 0<n := by omega
  have hm : f*s%4=1 := by rw [Nat.mul_mod,fm,sm]
  obtain ⟨H,hH⟩ := (show 4 ∣ f*s-1 by omega)
  have m := Nat.mul_le_mul h.fp h.sp
  have eq : 4*H+1=f*s := by omega
  have e : n*n=y*H := by
    have z := h.square
    rw [hH,← row] at z
    nlinarith
  have d : H ∣ n*n := ⟨y,by rw [mul_comm H y]; exact e⟩
  obtain ⟨a,b,ad,bd,ab⟩ := Nat.dvd_mul.mp d
  have cong : -((4:ℤ)*a*b) ≡ (1:ℤ) [ZMOD f] := by
    have v : 4*(a:ℤ)*b+1=(f:ℤ)*s := by
      exact_mod_cast (show 4*a*b+1=f*s by rw [mul_assoc,ab,eq])
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm,v]
    exact dvd_mul_right _ _
  have neg := jacobiSym.mod_left' cong
  rw [jacobiSym.neg _ of',ZMod.χ₄_nat_three_mod_four fm,jacobiSym.mul_left,
    jacobiSym.mul_left,jacobiSym.at_four of',one_mul,jacobiSym.one_left,
    DualSign.transfer op of' row (Nat.pos_of_dvd_of_pos ad np) ad,
    DualSign.transfer op of' row (Nat.pos_of_dvd_of_pos bd np) bd,
    ← jacobiSym.mul_left,← Nat.cast_mul,ab] at neg
  have one := jacobiSym.sq_one' (show (n:ℤ).gcd p=1 by
    rw [Int.gcd_natCast_natCast]; exact (hp.coprime_iff_not_dvd.mpr cn).symm)
  have v : (n:ℤ)^2=(y:ℤ)*H := by rw [sq]; exact_mod_cast e
  rw [v,jacobiSym.mul_left,show J((H:ℤ) | p) = -1 by omega,mul_neg_one] at one
  omega

def Allowed (y : ℕ) : Prop := 5 ≤ y ∧ y ≠ 8 ∧ y ≠ 9 ∧ y ≠ 16 ∧ y ≠ 18 ∧ y ≠ 25

theorem allowed (pp : p%24=1) (neg : J((y:ℤ) | p) = -1) : Allowed y := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have two : J(((2:ℕ):ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right' 2 op,show p%(4*2)=1 by omega]
    norm_num
  have three : J(((3:ℕ):ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right' 3 op,show p%(4*3)=1 by omega]
    norm_num
  have ns (a : ℕ) : y ≠ a^2 := by
    intro h
    rw [h,Nat.cast_pow,jacobiSym.pow_left] at neg
    nlinarith [sq_nonneg (J((a:ℤ) | p))]
  have nd (a : ℕ) : y ≠ 2*a^2 := by
    intro h
    rw [h,Nat.cast_mul,jacobiSym.mul_left,two,one_mul,Nat.cast_pow,jacobiSym.pow_left] at neg
    nlinarith [sq_nonneg (J((a:ℤ) | p))]
  have ne : y ≠ 3 := by intro h; rw [h,three] at neg; omega
  have h0 := ns 0
  have h1 := ns 1
  have h2 := ns 2
  have h3 := ns 3
  have h4 := ns 4
  have h5 := ns 5
  have u := nd 1
  have v := nd 2
  have w := nd 3
  unfold Allowed
  norm_num at *
  omega

#check negative
#print axioms negative
#print axioms allowed
end Multiple
