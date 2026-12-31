import ValleySeries
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Constructive attainment of the upper divisor gap. The fixed orbit is
parametrized by y = 71 mod 72. Primality is used only to obtain an
unbounded supply of squarefree parameters, never for the input p. -/
namespace UpperFamily
variable {y k a b d p n m z s : ℕ}

def next (k y a b : ℕ) : ℕ := k*y*b + 2*(y+4) - (a+2*b)

def trace (k y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,3)
  | i+1 => let (u,v) := trace k y i
           (v,next k y u v)

def conic (k y a b : ℕ) : Prop :=
  (a+b)^2 + (y+4)^2 + 4*y = k*y*a*b + 2*(a+b)*(y+4)

theorem step (yh : y%72=71) (kh : 3*k=y+4)
    (_pos : 0<a) (inc : a<b) :
    a+2*b+next k y a b = k*y*b+2*(y+4) ∧ b+y+5<next k y a b := by
  have ky : 5 ≤ k*y := by
    have := Nat.mul_le_mul (show 1≤k by omega) (show 71≤y by omega)
    omega
  have hi : 5*b ≤ k*y*b := Nat.mul_le_mul_right _ ky
  unfold next
  omega

theorem reflect (q : conic k y a b) (h : a+2*b+d=k*y*b+2*(y+4)) : conic k y b d := by
  unfold conic at *
  nlinarith only [q,congrArg (·*d) h,congrArg (·*a) h]

theorem properties (yh : y%72=71) (kh : 3*k=y+4) (i : ℕ) :
    let (u,v) := trace k y i
    0<u ∧ u<v ∧ conic k y u v ∧ (0 < i → u+y+5<v) := by
  induction i with
  | zero =>
    refine ⟨by decide,by decide,?_,by omega⟩
    unfold conic
    nlinarith only [congrArg (·*y) kh]
  | succ i ih =>
    obtain ⟨u,v,h⟩ : ∃ u v, trace k y i=(u,v) := ⟨_,_,rfl⟩
    rw [trace,h]
    rw [h] at ih
    change 0<u ∧ u<v ∧ conic k y u v ∧ _ at ih
    obtain ⟨eq,hi⟩ := step yh kh ih.1 ih.2.1
    exact ⟨by omega,by omega,reflect ih.2.2.1 eq,fun _ => hi⟩

/-- Compute residues without expanding any high-degree polynomials. -/
theorem advance (yh : y%72=71) (kh : 3*k=y+4) (i : ℕ)
    {u v w r t : ℕ}
    (h : (trace k y i).1 ≡ u [MOD 24] ∧ (trace k y i).2 ≡ v [MOD 24] ∧
      (trace k y i).1 ≡ r [MOD y] ∧ (trace k y i).2 ≡ t [MOD y])
    (j : u+2*v+w ≡ 23*v+2*27 [MOD 24])
    (l : r+t=4) :
    (trace k y (i+1)).1 ≡ v [MOD 24] ∧ (trace k y (i+1)).2 ≡ w [MOD 24] ∧
      (trace k y (i+1)).1 ≡ t [MOD y] ∧ (trace k y (i+1)).2 ≡ r [MOD y] := by
  obtain ⟨a,b,e⟩ : ∃ a b, trace k y i=(a,b) := ⟨_,_,rfl⟩
  have pr := properties yh kh i
  rw [e] at pr h
  change 0<a ∧ a<b ∧ _ at pr
  obtain ⟨hu,hv,hr,ht⟩ := h
  have eq := (step yh kh pr.1 pr.2.1).1
  rw [trace,e]
  refine ⟨hv,?_,ht,?_⟩
  · change next k y a b ≡ w [MOD 24]
    have q : k*y ≡ 23 [MOD 24] := by
      unfold Nat.ModEq
      rw [Nat.mul_mod,show k%24=1 by omega,show y%24=23 by omega]
    have yy : y+4 ≡ 27 [MOD 24] := by unfold Nat.ModEq; omega
    have m := (q.mul hv).add ((Nat.ModEq.refl 2).mul yy)
    apply (hu.add ((Nat.ModEq.refl 2).mul hv)).add_left_cancel
    change a+2*b+next k y a b ≡ _ [MOD 24]
    rw [eq]
    exact m.trans j.symm
  · change next k y a b ≡ r [MOD y]
    have q : y ≡ 0 [MOD y] := by simp [Nat.ModEq]
    have m := (((Nat.ModEq.refl k).mul q).mul ht).add
      ((Nat.ModEq.refl 2).mul (q.add (Nat.ModEq.refl 4)))
    apply (hr.add ((Nat.ModEq.refl 2).mul ht)).add_left_cancel
    change a+2*b+next k y a b ≡ _ [MOD y]
    rw [eq]
    exact m.trans (by rw [show k*0*t+2*(0+4)=r+2*t+r by omega])

theorem residues (yh : y%72=71) (kh : 3*k=y+4) :
    (trace k y 7).1 ≡ 3 [MOD 24] ∧ (trace k y 7).2 ≡ 4 [MOD 24] ∧
    (trace k y 7).1 ≡ 3 [MOD y] ∧ (trace k y 7).2 ≡ 1 [MOD y] := by
  have start : (trace k y 0).1 ≡ 1 [MOD 24] ∧ (trace k y 0).2 ≡ 3 [MOD 24] ∧
      (trace k y 0).1 ≡ 1 [MOD y] ∧ (trace k y 0).2 ≡ 3 [MOD y] :=
    ⟨.refl _,.refl _,.refl _,.refl _⟩
  have r1 := advance yh kh 0 (w:=20) start (by decide) rfl
  have r2 := advance yh kh 1 (w:=15) r1 (by decide) rfl
  have r3 := advance yh kh 2 (w:=13) r2 (by decide) rfl
  have r4 := advance yh kh 3 (w:=0) r3 (by decide) rfl
  have r5 := advance yh kh 4 (w:=17) r4 (by decide) rfl
  have r6 := advance yh kh 5 (w:=3) r5 (by decide) rfl
  exact advance yh kh 6 (w:=4) r6 (by decide) rfl

def Attains (y : ℕ) : Prop :=
  ∃ p n m z s R : ℕ, y<p ∧ 1<p ∧ p%24=1 ∧ 0<n ∧ 0<m ∧ 0<z ∧ n≤m ∧
    p.Coprime (n*m) ∧ 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)) ∧
    4*z=p*s+1 ∧ n*m=y*z ∧ (n.gcd m).gcd (p*z)=y ∧
    0<R ∧ R ∣ s ∧ 4*R=p+y+4

theorem common (yp : 0<y) (yn : y ∣ n) (line : n+m=y*s) (nmz : n*m=y*z)
    (sz : s.Coprime z) (p : ℕ) : (n.gcd m).gcd (p*z)=y := by
  have ym := (Nat.dvd_add_iff_right yn).mpr (show y ∣ n+m from ⟨s,line⟩)
  obtain ⟨i,hi⟩ := yn
  obtain ⟨j,hj⟩ := ym
  have s0 : i+j=s := by apply Nat.eq_of_mul_eq_mul_left yp; rw [mul_add,← hi,← hj,line]
  have z0 : i*(y*j)=z := by
    apply Nat.eq_of_mul_eq_mul_left yp
    rw [← mul_assoc,← hi,← hj,nmz]
  have gg : i.gcd j=1 := by
    apply Nat.eq_one_of_dvd_coprimes sz
    · rw [← s0]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    · rw [← z0]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hi,hj,Nat.gcd_mul_left,gg,mul_one,← z0]
  exact Nat.gcd_eq_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)

theorem make (yh : y%72=71) (kh : 3*k=y+4)
    (pos : 0<a) (high : a+y+5<b) (con : conic k y a b)
    (h1 : a ≡ 3 [MOD 24]) (h2 : b ≡ 4 [MOD 24])
    (h3 : a ≡ 3 [MOD y]) (h4 : b ≡ 1 [MOD y]) : Attains y := by
  let d := next k y a b
  obtain ⟨eq,more⟩ := step yh kh pos (show a<b by omega)
  change a+2*b+d=_ at eq
  change b+y+5<d at more
  unfold Nat.ModEq at h1 h2 h3 h4
  rw [Nat.mod_eq_of_lt (by omega : 3<y)] at h3
  rw [Nat.mod_eq_of_lt (by omega : 1<y)] at h4
  obtain ⟨p,hb⟩ : ∃ p, b=p+(y+4) := ⟨b-(y+4),by omega⟩
  have pp : 1<p := by omega
  have pm : p%24=1 := by omega
  have hky : k*y*b%4=0 := by rw [Nat.mul_mod,show b%4=0 by omega,mul_zero]; rfl
  obtain ⟨n,hn⟩ := (show 4 ∣ p+a by omega)
  obtain ⟨m,hm⟩ := (show 4 ∣ p+d by omega)
  obtain ⟨R,hr⟩ := (show 4 ∣ b by omega)
  let s := k*R
  have hs : k*b=4*s := by rw [hr]; unfold s; ring
  have np : 0<n := by omega
  have mp : 0<m := by omega
  have line : n+m=y*s := by nlinarith only [eq,hb,hn,hm,congrArg (y*·) hs]
  have init : (p+a)^2+4*y=k*y*a*b := by
    unfold conic at con
    rw [hb] at con ⊢
    nlinarith only [con]
  have z0 : 4*(n*m)=y*(p*s+1) := by
    rw [hn] at init
    nlinarith only [init,congrArg (fun t => a*y*t) hs,congrArg (fun t => y*s*t) hn,
      congrArg (fun t => 4*n*t) line]
  have cop : y.Coprime 4 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show y%4=3 by omega]; decide
  obtain ⟨z,nmz⟩ := cop.dvd_of_dvd_mul_left (show y ∣ 4*(n*m) from ⟨_,z0⟩)
  have hz : 4*z=p*s+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<y)
    rw [nmz] at z0
    nlinarith only [z0]
  have co : (p*s).Coprime (4*z) := by rw [hz,Nat.coprime_self_add_right]; simp
  have cz := Nat.Coprime.of_dvd_right (dvd_mul_left z 4) co
  have pz := Nat.Coprime.of_dvd_left (dvd_mul_right p s) cz
  have sz := Nat.Coprime.of_dvd_left (dvd_mul_left s p) cz
  have bb := Nat.div_add_mod b y
  have aa := Nat.div_add_mod a y
  have yp : y ∣ p+3 := by
    refine ⟨b/y-1,?_⟩
    rw [Nat.mul_sub,mul_one]; omega
  have yn : y ∣ n := by
    apply cop.dvd_of_dvd_mul_left
    refine ⟨b/y+a/y-1,?_⟩
    rw [Nat.mul_sub,Nat.mul_add,mul_one]; omega
  have py : p.Coprime y := by
    have y3 : y.Coprime 3 := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show y%3=2 by omega]; decide
    exact Nat.eq_one_of_dvd_coprimes y3 (Nat.gcd_dvd_right _ _)
      ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left p y)).mpr ((Nat.gcd_dvd_right p y).trans yp))
  have lower : y<p := by
    obtain ⟨j,ej⟩ := yp
    have hj : 2≤j := by
      by_contra! h
      interval_cases j <;> simp at ej; omega
    have := Nat.mul_le_mul_left y hj
    omega
  refine ⟨p,n,m,z,s,R,lower,pp,pm,np,mp,by omega,by omega,?_,?_,hz,nmz,
    common (by omega) yn line nmz sz p,by omega,dvd_mul_left _ _,by omega⟩
  · rw [nmz]; exact py.mul_right pz
  · calc
      _ = p*(n*m)*(4*z) := by ring
      _ = p*(n*m)*(p*s+1) := by rw [hz]
      _ = p*(n*m+p*z*(n+m)) := by rw [line,nmz]; ring
      _ = _ := by ring

theorem upper (yh : y%72=71) : Attains y := by
  obtain ⟨k,kh⟩ : ∃ k, 3*k=y+4 := ⟨(y+4)/3,by omega⟩
  obtain ⟨a,b,h⟩ : ∃ a b, trace k y 7=(a,b) := ⟨_,_,rfl⟩
  have pr := properties yh kh 7
  have mods := residues yh kh
  rw [h] at pr mods
  exact make yh kh pr.1 (pr.2.2.2 (by decide)) pr.2.2.1 mods.1 mods.2.1 mods.2.2.1 mods.2.2.2

theorem unbounded (T : ℕ) : ∃ y>T, Nat.Prime y ∧ y%72=71 ∧ Squarefree y ∧ y%2=1 ∧ Attains y := by
  have unit : IsUnit ((71 : ℕ) : ZMod 72) := (ZMod.isUnit_iff_coprime 71 72).mpr (by decide)
  obtain ⟨y,gt,pr,m⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit T
  have yh : y%72=71 := (ZMod.natCast_eq_natCast_iff y 71 72).mp m
  exact ⟨y,gt,pr,yh,pr.squarefree,by omega,upper yh⟩

#print axioms UpperFamily.unbounded
end UpperFamily
