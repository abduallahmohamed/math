import Deficit
import Mathlib.Tactic.NormNum.Prime

namespace ShiftRange
open Joint
variable {p q N : ℕ}

def Pair (p q N : ℕ) : Prop := ∃ a b : ℕ, a ∣ N ∧ b ∣ N ∧ q ∣ a+p*b

def Candidate (p q : ℕ) : Prop := ∃ D a d : ℕ, p < 4*D ∧ 2*D ≤ p ∧
  a ∣ D ∧ d ∣ D ∧ q*(4*D-p) = p^2+4*a*d

theorem forward (hp : 0 < p) (hq : q.Prime) (row : 4*N=p+q)
    (large : 3*p ≤ q) (hit : Pair p q N) : Candidate p q := by
  obtain ⟨a,b,ha,hb,k,hk⟩ := hit
  have np : 0 < N := by omega
  have ap := Nat.pos_of_dvd_of_pos ha np
  have al := Nat.le_of_dvd np ha
  have kp : 0 < k := by
    by_contra! z
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  obtain ⟨d,hd⟩ := hb
  have dp : 0 < d := by
    by_contra! z
    rw [show d = 0 by omega,mul_zero] at hd
    omega
  let D := k*d
  have eq : q*D = a*d+p*N := by
    unfold D
    rw [← mul_assoc,← hk,hd]
    ring
  have ad : a ∣ D := by
    have u : a ∣ q*D := by
      rw [eq]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ha p)
    have nd : ¬q ∣ a := fun h => by have := Nat.le_of_dvd ap h; omega
    exact (hq.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_left u
  have dd : d ∣ D := dvd_mul_left _ _
  have dl : d ≤ D := Nat.le_of_dvd (Nat.mul_pos kp dp) dd
  have bound : 2*D ≤ p := by
    have lo : 3*N ≤ q := by omega
    have le := Nat.mul_le_mul al dl
    have h : N*(2*D) ≤ N*p := by nlinarith [Nat.mul_le_mul_right D lo]
    exact Nat.le_of_mul_le_mul_left h np
  have identity : q*(4*D) = q*p+(p^2+4*a*d) := by
    nlinarith [congrArg (p*·) row]
  have strict : p < 4*D := by
    by_contra! z
    nlinarith [Nat.mul_le_mul_left q z]
  exact ⟨D,a,d,strict,bound,ad,dd,by rw [Nat.mul_sub,identity,Nat.add_sub_cancel_left]⟩

theorem reverse (hp : p.Prime) (row : 4*N=p+q) (c : Candidate p q) : Pair p q N := by
  obtain ⟨D,a,d,lo,hi,ad,dd,eq⟩ := c
  have pp := hp.pos
  have dp : 0 < D := by omega
  have dv := Nat.pos_of_dvd_of_pos dd dp
  rw [Nat.mul_sub] at eq
  have above := Nat.mul_le_mul_left q lo.le
  have e : q*D = a*d+p*N := by
    have v : q*(4*D) = p^2+4*a*d+q*p := (Nat.sub_eq_iff_eq_add above).mp eq
    nlinarith [congrArg (p*·) row]
  have cop : Nat.Coprime p D := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd dp h
    omega
  have div (u : ℕ) (hu : u ∣ D) (v : u ∣ a*d) : u ∣ N := by
    have tot := dvd_mul_of_dvd_right hu q
    rw [e] at tot
    exact (cop.of_dvd_right hu).symm.dvd_of_dvd_mul_left ((Nat.dvd_add_right v).mp tot)
  have an := div a ad (dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := div d dd (dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := dd
  refine ⟨a,b,an,⟨d,by rw [mul_comm]; exact hb⟩,k,?_⟩
  apply Nat.eq_of_mul_eq_mul_right dv
  rw [hb,hk] at e
  calc
    (a+p*b)*d = a*d+p*(d*b) := by ring
    _ = q*(d*k) := e.symm
    _ = q*k*d := by ring

theorem exactRange (hp : p.Prime) (hq : q.Prime) (row : 4*N=p+q)
    (large : 3*p ≤ q) : Pair p q N ↔ Candidate p q :=
  ⟨forward hp.pos hq row large, reverse hp row⟩

theorem bound (mod4 : p%4=1) (c : Candidate p q) :
    3*q ≤ 2*p^2 := by
  obtain ⟨D,a,d,lo,hi,ad,dd,eq⟩ := c
  have dp : 0 < D := by omega
  have h := Nat.mul_le_mul (Nat.le_of_dvd dp ad) (Nat.le_of_dvd dp dd)
  have x := Nat.mul_le_mul_left q (show 3 ≤ 4*D-p by omega)
  nlinarith [Nat.mul_le_mul hi hi]

#check exactRange
#print axioms forward
#print axioms reverse
#print axioms exactRange
#print axioms bound
end ShiftRange

namespace ShiftRange
open Joint
variable {p q N : ℕ}

theorem sharpBound (mod4 : p%4=1) (c : Candidate p q) :
    12*q ≤ 4*p^2+(p+3)^2 := by
  obtain ⟨D,a,d,lo,hi,ad,dd,eq⟩ := c
  have dp : 0 < D := by omega
  have h := Nat.mul_le_mul (Nat.le_of_dvd dp ad) (Nat.le_of_dvd dp dd)
  by_cases v : 4*D-p = 3
  · rw [v] at eq
    have u : p+3=4*D := by omega
    rw [u]
    nlinarith
  have le := Nat.mul_le_mul_left q (show 7 ≤ 4*D-p by omega)
  nlinarith [Nat.mul_le_mul hi hi]

theorem solution (hp : 0 < p) (row : 4*N=p+q) (hit : Pair p q N) : Sol p := by
  obtain ⟨a,b,u,v,h⟩ := hit
  exact split hp (by omega : 0 < N) row (dvd_mul_of_dvd_right u p)
    (Nat.mul_dvd_mul_left p v) h

theorem required [hq : Fact q.Prime] (hp : 0 < p) (row : 4*N=p+q) (large : 3*p ≤ q)
    {S : Finset (ZMod q)} (reprs : ∀ x ∈ S, ∃ d : ℕ, d ∣ N ∧ (d : ZMod q) = x)
    (hit : ¬ Miss (-(p : ZMod q)) S) : Candidate p q := by
  apply forward hp hq.out row large
  have npos : 0 < N := by omega
  by_contra no
  apply hit
  intro x hx
  obtain ⟨b,hb,rfl⟩ := reprs x hx
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := reprs _ h
    have dv : q ∣ a+b := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,e,neg_add_cancel]
    have := Nat.le_of_dvd (Nat.add_pos_left (Nat.pos_of_dvd_of_pos ha npos) b) dv
    have := Nat.le_of_dvd npos ha
    have := Nat.le_of_dvd npos hb
    omega
  intro h
  obtain ⟨a,ha,e⟩ := reprs _ h
  apply no
  exact ⟨a,b,ha,hb,by rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,e,
    neg_mul,neg_add_cancel]⟩

theorem cutoff [Fact q.Prime] (hp : 0 < p) (mod4 : p%4=1) (row : 4*N=p+q)
    (large : 3*p ≤ q) {B : List ℕ} (div : B.prod ∣ N)
    (hit : ¬ Miss (-(p : ZMod q)) (supp q B)) :
    12*q ≤ 4*p^2+(p+3)^2 := by
  apply sharpBound mod4
  apply required hp row large _ hit
  intro x hx
  obtain ⟨d,h,e⟩ := represented hx
  exact ⟨d,h.trans div,e⟩

#check cutoff
#print axioms sharpBound
#print axioms solution
#print axioms required
#print axioms cutoff
end ShiftRange
