import Multiple

namespace Multiple
variable {p n m z A B C R : ℕ}

/-- Clear denominators for an ordinary triple n,m,p*z and recover both labels.
No residue character assumptions are used. -/
theorem ofTriple (hp : p.Prime) (pp : p%4=1)
    (np : 0<n) (mp : 0<m) (zp : 0<z) (le : n≤m)
    (cn : ¬ p ∣ n) (cm : ¬ p ∣ m)
    (eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z))) :
    ∃ y s, 4*z=p*s+1 ∧ n*m=z*y ∧ n+m=y*s ∧
      Row p (4*n-p) (4*m-p) s y := by
  have pos := hp.pos
  have u : 4*n*m*z = n*m + p*z*(n+m) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    nlinarith
  have above : p < 4*n := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (m*z) bad
    nlinarith [Nat.mul_pos np mp,Nat.zero_le (p*z*n)]
  have cop := (hp.coprime_iff_not_dvd.mpr cn).mul_right (hp.coprime_iff_not_dvd.mpr cm)
  have t : (4*z-1)*(n*m)=p*(z*(n+m)) := by
    rw [Nat.sub_mul,one_mul]
    have a : 4*z*(n*m)=n*m+p*(z*(n+m)) := by nlinarith
    omega
  obtain ⟨s,hs⟩ := cop.dvd_of_dvd_mul_right
    (show p ∣ (4*z-1)*(n*m) from ⟨_,t⟩)
  have line : 4*z=p*s+1 := by omega
  have sm : s%4=3 := by
    have r : (p*s+1)%4=0 := by rw [← line,Nat.mul_mod]; simp
    rw [Nat.add_mod,Nat.mul_mod,pp] at r
    omega
  have v : s*(n*m)=z*(n+m) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [← mul_assoc,← hs,t]
  have d : z ∣ n*m := by
    have w : z ∣ p*s*(n*m)+n*m := by
      rw [← add_one_mul,← line]
      exact dvd_mul_of_dvd_left (dvd_mul_left z 4) _
    rw [mul_assoc p s,v] at w
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mp w
  obtain ⟨y,hy⟩ := d
  have a : n+m=y*s := by
    apply Nat.eq_of_mul_eq_mul_left zp
    rw [← v,← mul_assoc z y s,← hy,mul_comm]
  refine ⟨y,s,line,hy,a,⟨by omega,by omega,by omega,?_,by rw [mul_assoc 4 y s,← a]; omega⟩⟩
  have t1 : 4*n-p+p=4*n := by omega
  have t2 : 4*m-p+p=4*m := by omega
  nlinarith [congrArg (·*y) line,congrArg (p*·) a,
    congrArg (·*(4*m-p)) t1,congrArg (4*n*·) t2,
    congrArg (p*·) t1,congrArg (p*·) t2]

#check ofTriple
#print axioms ofTriple
end Multiple
