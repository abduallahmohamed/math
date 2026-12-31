import ValleyMain
open scoped NumberTheorySymbols

namespace IntegralGap
open Multiple
variable {p n m z A B C R : ℕ}

/-- Clear denominators for an ordinary triple n,m,p*z and recover both labels.
No residue character assumptions are used. -/
theorem ofTriple (hp : 0 < p) (pp : p%4=1)
    (np : 0<n) (mp : 0<m) (zp : 0<z) (le : n≤m)
    (cop : p.Coprime (n*m))
    (eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z))) :
    ∃ y s, 4*z=p*s+1 ∧ n*m=z*y ∧ n+m=y*s ∧
      Row p (4*n-p) (4*m-p) s y := by
  have pos := hp
  have u : 4*n*m*z = n*m + p*z*(n+m) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    nlinarith
  have above : p < 4*n := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (m*z) bad
    nlinarith [Nat.mul_pos np mp,Nat.zero_le (p*z*n)]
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

variable {p f F s y n : ℕ}

/-- The ordinary parameter y has negative character, including when f is composite. -/
theorem negative (pp : p%4=1) (cn : p.Coprime n)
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
    rw [Int.gcd_natCast_natCast]; exact cn.symm)
  have v : (n:ℤ)^2=(y:ℤ)*H := by rw [sq]; exact_mod_cast e
  rw [v,jacobiSym.mul_left,show J((H:ℤ) | p) = -1 by omega,mul_neg_one] at one
  omega

theorem intrinsic (np : 0<n) (mp : 0<m) (zp : 0<z)
    (cop : p.Coprime (n*m)) (line : 4*z=p*s+1)
    (nm : n*m=z*y) (add : n+m=y*s) :
    ∃ A : ℕ, y=Nat.gcd (Nat.gcd n m) (p*z)*A^2 := by
  obtain ⟨a,b,co,en,em⟩ := Nat.exists_coprime n m
  let g := Nat.gcd n m
  change n=a*g at en
  change m=b*g at em
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ np
  have ap : 0<a := Nat.pos_of_mul_pos_right (by rw [← en]; exact np : 0<a*g)
  have bp : 0<b := Nat.pos_of_mul_pos_right (by rw [← em]; exact mp : 0<b*g)
  have gc : g.Coprime p := (cop.of_dvd_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n m) m)).symm
  have eq : g*s*(a*b)=z*(a+b) := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      _ = a*g*(b*g)*s := by ring
      _ = z*(n+m) := by rw [← en,← em,nm,mul_assoc,← add]
      _ = _ := by rw [show n+m=(a+b)*g by rw [add_mul,← en,← em]]; ring
  have cab : (a*b).Coprime (a+b) := by
    apply Nat.Coprime.mul_left
    · rw [add_comm,Nat.coprime_add_self_right]; exact co
    · rw [Nat.coprime_add_self_right]; exact co.symm
  obtain ⟨d,ed⟩ := cab.dvd_of_dvd_mul_right
    (show a*b ∣ z*(a+b) by rw [← eq]; exact dvd_mul_left _ _)
  have cs : z.Coprime s := by
    apply Nat.coprime_of_dvd'
    intro q hq h1 h2
    have w : q ∣ p*s+1 := by rw [← line]; exact dvd_mul_of_dvd_right h1 _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h2 p)).mp w
  have eq2 : g*s=d*(a+b) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ap bp)
    rw [eq,ed]; ring
  obtain ⟨A,ea⟩ := (cs.of_dvd_left (show d ∣ z from ⟨_,ed.trans (mul_comm _ _)⟩)).dvd_of_dvd_mul_right
    (show d ∣ g*s by rw [eq2]; exact dvd_mul_right _ _)
  have eq3 : a+b=A*s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos (show d ∣ g from ⟨_,ea⟩) gp)
    rw [← eq2,ea,mul_assoc]
  have ca : A.Coprime (a*b) := cab.symm.of_dvd_left ⟨_,eq3⟩
  have gd : Nat.gcd g (p*z)=d := by
    rw [Nat.gcd_comm,gc.symm.gcd_mul_left_cancel,Nat.gcd_comm,ea,ed,mul_comm (a*b),Nat.gcd_mul_left,ca,mul_one]
  refine ⟨A,?_⟩
  change y=Nat.gcd g (p*z)*A^2
  rw [gd]
  apply Nat.eq_of_mul_eq_mul_left zp
  rw [← nm, en, em, ed,ea]; ring

#print axioms intrinsic

def Kernel (D K : ℕ) : Prop :=
  K%2=1 ∧ Squarefree K ∧ ∃ u, D=K*u^2 ∨ D=2*K*u^2

theorem existsKernel (D : ℕ) : ∃ K, Kernel D K := by
  obtain ⟨u,d,h,hs⟩ := exists_sq_mul_squarefree D
  by_cases ev : 2 ∣ d
  · obtain ⟨K,rfl⟩ := ev
    have bad := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    refine ⟨K,by omega, hs.squarefree_of_dvd (dvd_mul_left K 2), u, Or.inr ?_⟩
    rw [← h,mul_comm]
  · exact ⟨d,by omega,hs,u,Or.inl (h.symm.trans (mul_comm _ _))⟩

theorem prepare {K : ℕ} (pp : p%24=1)
    (np : 0<n) (mp : 0<m) (zp : 0<z) (le : n≤m)
    (cop : p.Coprime (n*m))
    (eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)))
    (ker : Kernel (Nat.gcd (Nat.gcd n m) (p*z)) K) :
    ∃ s y, 4*z=p*s+1 ∧ n*m=z*y ∧ n+m=y*s ∧ s%4=3 ∧
      (4*n-p)%4=3 ∧ Row p (4*n-p) (4*m-p) s y ∧
      J((K:ℤ) | p) = -1 ∧ 5≤K ∧ ∃ v, 0<v ∧ (y=K*v^2 ∨ y=2*K*v^2) := by
  have pp4 : p%4=1 := by omega
  obtain ⟨y,s,line,nm,add,row⟩ := ofTriple (by omega) pp4 np mp zp le cop eq
  have sm : s%4=3 := by
    have r : (p*s+1)%4=0 := by rw [← line,Nat.mul_mod]; simp
    rw [Nat.add_mod,Nat.mul_mod,pp4] at r
    omega
  have fp := row.fp
  have neg := negative pp4 (cop.of_dvd_right (dvd_mul_right n m)) (by omega) sm row
  obtain ⟨A,hA⟩ := intrinsic np mp zp cop line nm add
  obtain ⟨u,hu⟩ := ker.2.2
  let v := u*A
  have hv : y=K*v^2 ∨ y=2*K*v^2 := by
    dsimp [v]
    rw [hA,mul_pow,← mul_assoc,← mul_assoc]
    rcases hu with h|h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have vp : 0<v := by
    by_contra! h
    have a := Nat.mul_pos np mp
    rcases hv with hy|hy <;> simp [show v=0 by omega] at hy <;> simp [hy] at nm <;> omega
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have two : J(((2:ℕ):ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right' 2 op,show p%(4*2)=1 by omega]
    norm_num
  have kn : J((K:ℤ) | p) = -1 := by
    have e : J((K:ℤ) | p)*J((v:ℤ) | p)^2 = -1 := by
      rcases hv with h|h
      · rw [h,Nat.cast_mul,jacobiSym.mul_left,Nat.cast_pow,jacobiSym.pow_left] at neg
        exact neg
      · rw [h,Nat.cast_mul,jacobiSym.mul_left,Nat.cast_mul,jacobiSym.mul_left,
          two,one_mul,Nat.cast_pow,jacobiSym.pow_left] at neg
        exact neg
    rcases jacobiSym.trichotomy (v:ℤ) p with h|h|h <;> rw [h] at e <;> norm_num at e <;> omega
  exact ⟨s,y,line,nm,add,sm,by omega,row,kn,(allowed pp kn).1,v,vp,hv⟩

#print axioms existsKernel
#print axioms prepare
end IntegralGap
