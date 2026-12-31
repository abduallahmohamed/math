import Offset

namespace Offset
variable {p r y s g f W x A B : ℕ}

/-- The smaller first shift is bounded whenever both s and y are
at least constant multiples of p. The parameter y is NY/M. -/
theorem firstBound (gap : Gap p r y s g) (small : f+2*g+p=2*y*s)
    (hs : p ≤ x*s) (hy : p ≤ W*y) : f ≤ W*x+4 := by
  obtain ⟨rp,yp,e,sm,m⟩ := gap
  have sp : 0 < s := by omega
  have big := Nat.mul_le_mul hy hs
  have extra : y ≤ y*s := Nat.le_mul_of_pos_right y sp
  have u : f+2*g=y*s+r := by nlinarith
  have v : (f+2*g)^2=p^2+4*y+4*g^2 := by rw [u,e]; nlinarith
  have prod : f*(f+4*g)=p^2+4*y := by nlinarith
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos yp sp)
  calc
    f*(y*s) ≤ f*(f+4*g) := Nat.mul_le_mul_left f (by omega)
    _ = p^2+4*y := prod
    _ ≤ (W*x+4)*(y*s) := by nlinarith

/-- If Ap+B=xs, clearing the square test gives a quadratic in p. -/
def lead (x A y : ℤ) := y*A*(y*A-x)
def mid (x B A y : ℤ) := y*B*(2*y*A-x)
def constantTerm (x B y : ℤ) := y^2*B^2-y*x^2

theorem polynomial (gap : Gap p r y s g) (form : A*p+B=x*s) :
    ((x:ℤ)*g)^2 = lead x A y*(p:ℤ)^2 + mid x B A y*p + constantTerm x B y := by
  obtain ⟨_,_,e,_,m⟩ := gap
  have t : (g:ℤ)^2+y=(r:ℤ)*(p+r) := by exact_mod_cast m
  have u : (p:ℤ)+r=(y:ℤ)*s := by exact_mod_cast e.symm
  have z : (x:ℤ)*s=(A:ℤ)*p+B := by exact_mod_cast form.symm
  have a : (x:ℤ)*(p+r)=(y:ℤ)*(A*p+B) := by rw [u,← z]; ring
  have w : (x:ℤ)*r=((y:ℤ)*A-x)*p+y*B := by linear_combination a
  unfold lead mid constantTerm
  linear_combination (x:ℤ)^2*t + ((x:ℤ)*(p+r))*w + (((y:ℤ)*A-x)*p+y*B)*a

theorem discriminant (x B A y : ℤ) :
    mid x B A y ^ 2 - 4*lead x A y*constantTerm x B y =
      y^2*x^2*(B^2+4*A*(y*A-x)) := by
  unfold lead mid constantTerm
  ring

#check firstBound
#check polynomial
#print axioms firstBound
#print axioms polynomial
#print axioms discriminant
end Offset

namespace Offset

/-- The scaled initial values u=Ap+B and v=Af lie on this conic. -/
theorem conic {A B x p f y s : ℤ} (form : A*p+B=x*s)
    (shift : (p+f)^2+4*y=4*y*f*s) :
    x*((A*p+B+A*f-B)^2+4*A^2*y)=4*A*y*(A*p+B)*(A*f) := by
  linear_combination x*A^2*shift - 4*A^2*f*y*form

/-- Clearing the neighbor recurrence over the rationals. -/
theorem minimumIdentity {a b d B m S : ℚ}
    (sum : b+d=(S-2)*a+2*B) (prod : b*d=(a-B)^2+m*S) :
    (a*b-m)*(a*d-m)=(a^2-B*a+m)^2 := by
  linear_combination a^2*prod - a*m*sum

theorem zeroFactor {A B p a x s : ℤ} (form : A*p+B=x*s)
    (zero : a*(B-a)=A*x) :
    (A*p+a)*(A*p+B-a)=A*x*(p*s+1) := by
  linear_combination A*p*form + zero

#print axioms conic
#print axioms minimumIdentity
#print axioms zeroFactor
end Offset
