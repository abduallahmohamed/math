import Ordinary

namespace Multiple
variable {a b d B P S : ℕ}

def Curve (B P S a b : ℕ) : Prop :=
  (a+b)^2+B^2+P=S*a*b+2*B*(a+b)

theorem Curve.symm (h : Curve B P S a b) : Curve B P S b a := by
  unfold Curve at *
  nlinarith

theorem reflectPoint (pos : 0<P) (h : Curve B P S a b) :
    ∃ d, 0<d ∧ Curve B P S a d ∧ b+d+2*a=S*a+2*B ∧
      b*d+2*B*a=a^2+B^2+P := by
  unfold Curve at h
  have z : b*(b+2*a)+a^2+B^2+P=b*(S*a+2*B)+2*B*a := by nlinarith
  have hi : b+2*a < S*a+2*B := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_left b bad, sq_nonneg ((a:ℤ)-B)]
  let d := S*a+2*B-(b+2*a)
  have sum : b+d+2*a=S*a+2*B := by unfold d; omega
  have prod : b*d+2*B*a=a^2+B^2+P := by nlinarith [congrArg (b*·) sum]
  refine ⟨d,by omega,?_,sum,prod⟩
  unfold Curve
  nlinarith [congrArg (d*·) sum]

structure Bottom (B P S a b d : ℕ) : Prop where
  pos : 0<a
  ab : a≤b
  bd : b≤d
  curve : Curve B P S a b
  sum : b+d+2*a=S*a+2*B
  prod : b*d+2*B*a=a^2+B^2+P

theorem minimize (ap : 0<a) (bp : 0<b) (pos : 0<P) (h : Curve B P S a b) :
    ∃ i j l, Bottom B P S i j l := by
  classical
  have ex : ∃ i, 0 < i ∧ ∃ j, 0 < j ∧ Curve B P S i j := ⟨a,ap,b,bp,h⟩
  let i := Nat.find ex
  obtain ⟨ip,j,jp,c⟩ := Nat.find_spec ex
  change 0 < i at ip
  change Curve B P S i j at c
  have ij : i≤j := Nat.find_min' ex ⟨jp,i,ip,c.symm⟩
  obtain ⟨l,lp,r,sum,prod⟩ := reflectPoint pos c
  have il : i≤l := Nat.find_min' ex ⟨lp,i,ip,r.symm⟩
  rcases le_total j l with u|u
  · exact ⟨i,j,l,ip,ij,u,c,sum,prod⟩
  exact ⟨i,l,j,ip,il,u,r,by omega,by rw [mul_comm l j]; exact prod⟩

theorem Bottom.size (h : Bottom B P S a b d) :
    S*a^2+4*B*a ≤ 4*a^2+B^2+P := by
  obtain ⟨_,ab,bd,_,sum,prod⟩ := h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (ab.trans bd)
  have comp : a*(b+d) ≤ b*d+a^2 := by rw [hu,hv]; nlinarith [Nat.zero_le (u*v)]
  nlinarith [congrArg (a*·) sum]

theorem Bottom.neighbor (h : Bottom B P S a b d) :
    S*a*b+2*B*b+4*B*a ≤ 2*(a^2+B^2+P)+2*a*b := by
  nlinarith [h.prod,congrArg (b*·) h.sum,Nat.mul_le_mul_left b h.bd]

#check minimize
#print axioms Curve.symm
#print axioms reflectPoint
#print axioms minimize
#print axioms Bottom.size
#print axioms Bottom.neighbor
end Multiple
