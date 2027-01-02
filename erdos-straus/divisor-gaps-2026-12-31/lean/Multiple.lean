import Second

namespace Multiple
variable {p f F s y A B C R : ℕ}

/-- The two ordinary identities with the first labels sorted. -/
structure Row (p f F s y : ℕ) : Prop where
  fp : 3 ≤ f
  sp : 3 ≤ s
  le : f ≤ F
  prod : f*F=p^2+4*y
  sum : f+F+2*p=4*y*s

theorem Row.square (h : Row p f F s y) : 4*y*(f*s-1)=(p+f)^2 := by
  have u := Nat.mul_le_mul h.fp h.sp
  rw [Nat.mul_sub,mul_one]
  have eq : 4*y*(f*s)=(p+f)^2+4*y := by
    nlinarith [h.prod,congrArg (f*·) h.sum]
  omega

theorem Row.small (h : Row p f F s y) : f ≤ p := by
  have u : f*f*s+F ≤ f*F*s+f := by
    have a := Nat.mul_le_mul h.fp h.sp
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f*s by omega)
    nlinarith [Nat.mul_le_mul_right j h.le,congrArg (F*·) hj,congrArg (f*·) hj]
  have v : f*f*s ≤ p^2*s+2*(p+f) := by
    nlinarith [h.sum,congrArg (·*s) h.prod]
  by_contra! bad
  have r : p^2+2*p+1 ≤ f^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_right (p+f) h.sp,Nat.mul_le_mul_left s
      (show p^2+(p+f) ≤ f^2 by nlinarith),h.fp]

theorem residue (h : Row p f F s y) (form : A*p+B=C*R) (div : R ∣ f ∨ R ∣ F) :
    R ∣ B^2+4*A^2*y := by
  have w : R ∣ f*F := div.elim (fun d => dvd_mul_of_dvd_left d F)
    (fun d => dvd_mul_of_dvd_right d f)
  have m : R ∣ A*p+B := ⟨C,by rw [form,mul_comm]⟩
  have e : (B^2+4*A^2*y)+(A*p+B)^2=A^2*(f*F)+2*B*(A*p+B) := by
    rw [h.prod]; ring
  apply (Nat.dvd_add_left (dvd_pow m (by decide : 2 ≠ 0))).mp
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right w _) (dvd_mul_of_dvd_right m _)

theorem linear (h : Row p f F s y) (form : A*p+B=C*R) (div : R ∣ F)
    (ap : 0 < A) : R+2*A*B ≤ A^2*f+B^2*s ∧ R ∣ (A^2*f+B^2*s-2*A*B) := by
  have u := residue h form (Or.inr div)
  have m : R ∣ A*p+B := ⟨C,by rw [form,mul_comm]⟩
  have e : (A^2*f+B^2*s)+(A^2*F+2*A*(A*p+B))=(B^2+4*A^2*y)*s+2*A*B := by
    nlinarith [congrArg (A^2*·) h.sum]
  let Z := A^2*f+B^2*s-2*A*B
  have t : 2*A*B < A^2*f+B^2*s := by
    nlinarith [Nat.mul_le_mul_left (A^2) h.fp,Nat.mul_le_mul_left (B^2) h.sp,
      sq_nonneg ((A:ℤ)-B)]
  have eq : Z+2*A*B=A^2*f+B^2*s := Nat.sub_add_cancel t.le
  rw [← eq,add_right_comm] at e
  have dv : R ∣ Z := by
    apply (Nat.dvd_add_left (dvd_add (dvd_mul_of_dvd_right div (A^2))
      (dvd_mul_of_dvd_right m (2*A)))).mp
    rw [Nat.add_right_cancel e]
    exact dvd_mul_of_dvd_left u _
  have le := Nat.le_of_dvd (by omega : 0<Z) dv
  refine ⟨?_,dv⟩
  omega

#check linear
#print axioms Row.small
#print axioms Row.square
#print axioms residue
#print axioms linear
end Multiple

namespace Multiple
variable {p f F s y A B C R : ℕ}

theorem product (h : Row p f F s y) (form : A*p+B=C*R) (div : R ∣ f ∨ R ∣ F)
    (rp : 0 < R) (big : 2*B^2 ≤ R) (bp : 0 < B) :
    f*s ≤ 8*C^2*R := by
  have t := Nat.le_of_dvd (by positivity : 0 < B^2+4*A^2*y) (residue h form div)
  have a : R ≤ 8*A^2*y := by nlinarith
  have b : A*(p+f)+2*B ≤ 2*(C*R) := by nlinarith [Nat.mul_le_mul_left A h.small]
  have c : (A*(p+f))^2+R ≤ (2*(C*R))^2 := by
    have z : 0<C := Nat.pos_of_dvd_of_pos (show C ∣ A*p+B from ⟨R,form⟩) (by omega)
    have u : R ≤ C*R := Nat.le_mul_of_pos_left R z
    have e : A*(p+f)+1 ≤ 2*(C*R) := by omega
    nlinarith [Nat.mul_le_mul_right (A*(p+f)+2*(C*R)) e]
  have w : R*(f*s-1) ≤ 2*(A*(p+f))^2 := by
    have eq := congrArg (fun n => 2*A^2*n) h.square
    nlinarith [Nat.mul_le_mul_right (f*s-1) a]
  have pos := Nat.mul_le_mul h.fp h.sp
  have eq := congrArg (R*·) (Nat.sub_add_cancel (by omega : 1 ≤ f*s))
  apply Nat.le_of_mul_le_mul_left _ rp
  nlinarith

theorem first (h : Row p f F s y) (form : A*p+B=C*R) (div : R ∣ f ∨ R ∣ F)
    (ap : 0 < A) (bp : 0 < B) :
    min f s ≤ 8*C^2*(A^2+B^2) := by
  have cp : 0 < C := Nat.pos_of_dvd_of_pos (show C ∣ A*p+B from ⟨R,form⟩) (by omega)
  have rp : 0 < R := Nat.pos_of_dvd_of_pos (show R ∣ A*p+B from ⟨C,by rw [form,mul_comm]⟩) (by omega)
  by_cases big : 2*B^2 ≤ R
  · have w := product h form div rp big bp
    have sum : R ≤ A^2*f+B^2*s := by
      rcases div with d|d
      · have a := Nat.le_of_dvd (show 0<f from by have := h.fp; omega) d
        have t := Nat.le_mul_of_pos_left f (show 0 < A^2 by positivity)
        omega
      have := (linear h form d ap).1
      omega
    have u : R*min f s ≤ (A^2+B^2)*(f*s) := by
      nlinarith [Nat.mul_le_mul_right (min f s) sum,
        Nat.mul_le_mul_left (A^2*f) (min_le_right f s),
        Nat.mul_le_mul_left (B^2*s) (min_le_left f s)]
    apply Nat.le_of_mul_le_mul_left _ rp
    nlinarith [Nat.mul_le_mul_left (A^2+B^2) w]
  have a := Nat.le_mul_of_pos_left p ap
  have b : C ≤ C^2 := by nlinarith
  have t := Nat.mul_le_mul_left C (show R ≤ 2*B^2 by omega)
  apply (min_le_left f s).trans
  apply h.small.trans
  nlinarith [Nat.mul_le_mul_right (B^2) b]

#check first
#print axioms product
#print axioms first
end Multiple
