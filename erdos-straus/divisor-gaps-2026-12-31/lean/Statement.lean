import Codes
import Kappa
import Mathlib.Tactic.FieldSimp
namespace Counts
open IntegralGap

def row (p n m z : ℕ) : Prop :=
  1<p ∧ p%24=1 ∧ 0<n ∧ n≤m ∧ 0<z ∧ p.Coprime (n*m) ∧
    (4:ℚ)/p = 1/(n:ℚ)+1/(m:ℚ)+1/((p:ℚ)*z)

def mark (p n m z R : ℕ) : Data := ⟨p,n,m,z,(4*z-1)/p,n*m/z,R⟩

theorem clear {p n m z : ℕ} (pp:0<p) (np:0<n) (mp:0<m) (zp:0<z) :
    ((4:ℚ)/p = 1/(n:ℚ)+1/(m:ℚ)+1/((p:ℚ)*z)) ↔
    4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)) := by
  have pos : (p:ℚ)≠0 := by positivity
  have aux : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)) ↔
      4*n*m*z=n*m+n*(p*z)+m*(p*z) := by
    constructor
    · intro h; apply Nat.eq_of_mul_eq_mul_left pp; nlinarith
    · intro h; nlinarith [congrArg (p*·) h]
  rw [aux]
  have n0 : (n:ℚ)≠0 := by positivity
  have m0 : (m:ℚ)≠0 := by positivity
  have z0 : (z:ℚ)≠0 := by positivity
  field_simp
  constructor
  · intro h
    exact_mod_cast (show 4*(n:ℚ)*m*z=n*m+n*(p*(z:ℚ))+m*(p*(z:ℚ)) by linarith)
  · intro h
    have q : 4*(n:ℚ)*m*z=n*m+n*(p*(z:ℚ))+m*(p*(z:ℚ)) := by exact_mod_cast h
    linarith

theorem valid_iff (d : Data) : Valid d ↔
    row d.p d.n d.m d.z ∧ 0<d.R ∧ d.R ∣ (4*d.z-1)/d.p ∧
    d=mark d.p d.n d.m d.z d.R := by
  constructor
  · intro h
    have pos : 0<d.p := by have := h.big; omega
    have s : (4*d.z-1)/d.p=d.s := by rw [h.line,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]
    have y : d.n*d.m/d.z=d.y := by rw [h.nm,Nat.mul_div_cancel_left _ h.zp]
    refine ⟨⟨h.big,h.pp,h.np,h.le,h.zp,h.cop,
      (clear pos h.np (h.np.trans_le h.le) h.zp).mpr h.eq⟩,h.rp,by rw [s]; exact h.div,?_⟩
    unfold mark
    rw [s,y]
  · rintro ⟨⟨big,pp,np,le,zp,cop,frac⟩,rp,div,ident⟩
    have pos : 0<d.p := by omega
    have eq := (clear pos np (np.trans_le le) zp).mp frac
    obtain ⟨y,s,line,nm,add,_⟩ := IntegralGap.ofTriple pos (by omega) np
      (np.trans_le le) zp le cop eq
    have es : d.s=s := by
      have h := congrArg Data.s ident
      change d.s=(4*d.z-1)/d.p at h
      rwa [line,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos] at h
    have ey : d.y=y := by
      have h := congrArg Data.y ident
      change d.y=d.n*d.m/d.z at h
      rwa [nm,Nat.mul_div_cancel_left _ zp] at h
    rw [line,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos] at div
    subst s y
    exact ⟨big,pp,np,le,zp,cop,eq,line,nm,add,rp,div⟩

def K (d : Data) : ℕ := kappa (Nat.gcd (Nat.gcd d.n d.m) (d.p*d.z))

theorem kernel_pos {d : Data} (h : Valid d) :
    Nat.gcd (Nat.gcd d.n d.m) (d.p*d.z) ≠ 0 :=
  (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ h.np)).ne'

theorem equality_iff (d : Data) : EqualityRow d ↔ Valid d ∧
    6*K d + 28*d.R = 7*d.p+11 := by
  constructor
  · rintro ⟨h,k,c,hk,off,g⟩
    have : k=K d := hk.eq_kappa (kernel_pos h)
    exact ⟨h,by omega⟩
  · rintro ⟨h,eq⟩
    have ker := (kernel_iff (kernel_pos h)).mpr (rfl : K d = _)
    have s := IntegralGap.prepare h.pp h.np (h.np.trans_le h.le) h.zp h.le h.cop h.eq ker
    obtain ⟨_,_,_,_,_,_,_,_,_,kl,_⟩ := s
    exact ⟨h,K d,d.p-4*d.R,ker,by omega,by omega⟩

#print axioms valid_iff
#print axioms equality_iff
end Counts
