import Range
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open scoped NumberTheorySymbols
namespace DualSign

/-- Transfer the character of any divisor of (p+h)/4 from p to h.
The residue 4m-1 represents -1 for the denominator of the Jacobi symbol. -/
theorem transfer {p h D m : ℕ} (op : Odd p) (oh : Odd h) (row : 4*D=p+h)
    (mp : 0 < m) (md : m ∣ D) : J((m:ℤ) | h) = J((m:ℤ) | p) := by
  let r := 4*m-1
  have hr : (r:ℤ) = 4*(m:ℤ)-1 := by unfold r; omega
  have ro : Odd r := Nat.odd_iff.mpr (by unfold r; omega)
  have jr : J((m:ℤ) | r) = 1 := by
    have he : (1:ℤ) ≡ 4*(m:ℤ) [ZMOD r] := by rw [Int.modEq_iff_dvd,← hr]
    have v := jacobiSym.mod_left' he
    rw [jacobiSym.one_left,jacobiSym.mul_left,jacobiSym.at_four ro,one_mul] at v
    exact v.symm
  have same : h ≡ r*p [MOD 4*m] := by
    obtain ⟨u,e⟩ := md
    have hv : (4:ℤ)*m*u = (p:ℤ)+h := by
      exact_mod_cast (show 4*m*u = p+h by rw [mul_assoc,← e,row])
    rw [Nat.modEq_iff_dvd]
    refine ⟨(p:ℤ)-u,?_⟩
    push_cast
    rw [hr]
    linear_combination hv
  rw [jacobiSym.mod_right' m oh,show h % (4*m) = (r*p)%(4*m) from same,
      ← jacobiSym.mod_right' m (ro.mul op),jacobiSym.mul_right' _ ro.pos.ne' op.pos.ne',
      jr,one_mul]

/-- Neither shift is required to be prime. -/
theorem opposite {p q h D a d : ℕ} (pp : p%4=1) (oq : Odd q) (mh : h%4=3)
    (co : p.Coprime h) (row : 4*D=p+h) (ad : a ∣ D) (dd : d ∣ D)
    (norm : q*h = p^2+4*a*d) : J((p:ℤ) | q) * J((p:ℤ) | h) = -1 := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have oh : Odd h := Nat.odd_iff.mpr (by omega)
  have dp : 0 < D := by omega
  have hp : (p:ℤ).gcd h = 1 := by rw [Int.gcd_natCast_natCast]; exact co
  have eq : (q:ℤ)*h = (p:ℤ)^2+4*a*d := by exact_mod_cast norm
  have sign : J((4:ℤ)*a*d | h) = -1 := by
    have cong : -((4:ℤ)*a*d) ≡ (p:ℤ)^2 [ZMOD h] := by
      rw [Int.modEq_iff_dvd,sub_neg_eq_add,← eq]
      exact dvd_mul_left _ _
    have v := jacobiSym.mod_left' cong
    rw [jacobiSym.neg _ oh,ZMod.χ₄_nat_three_mod_four mh,jacobiSym.sq_one' hp] at v
    omega
  have cong : (q:ℤ)*h ≡ (4:ℤ)*a*d [ZMOD p] := by
    rw [eq,Int.modEq_iff_dvd]
    exact ⟨-(p:ℤ),by ring⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four pp oq,
      jacobiSym.quadratic_reciprocity_one_mod_four pp oh,
      ← jacobiSym.mul_left,jacobiSym.mod_left' cong,
      jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four op]
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four oh,
      transfer op oh row (Nat.pos_of_dvd_of_pos ad dp) ad,
      transfer op oh row (Nat.pos_of_dvd_of_pos dd dp) dd] at sign
  exact sign

#check opposite
#print axioms transfer
#print axioms opposite
end DualSign

namespace DualSign
open ShiftRange
variable {p q N : ℕ}

theorem twin {D a d : ℕ} (hp : p.Prime) (row : 4*N=p+q)
    (lo : p < 4*D) (hi : 2*D ≤ p) (ad : a ∣ D) (dd : d ∣ D)
    (eq : q*(4*D-p) = p^2+4*a*d) : Pair p (4*D-p) D := by
  let h := 4*D-p
  have dp : 0 < D := by omega
  have dv := Nat.pos_of_dvd_of_pos dd dp
  have hr : 4*D=p+h := by unfold h; omega
  have norm : q*h = p^2+4*a*d := eq
  have e : h*N = a*d+p*D := by
    nlinarith [congrArg (p*·) hr,congrArg (h*·) row]
  have dn : d ∣ N := by
    have tot : d ∣ h*N := by
      rw [e]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right dd p)
    have cop := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ D by
      intro v
      have := Nat.le_of_dvd dp v
      omega)
    have ch : Nat.Coprime h D := by
      have gd := Nat.gcd_dvd_right h D
      have gh := Nat.gcd_dvd_left h D
      have gp : h.gcd D ∣ p := by
        have v := dvd_mul_of_dvd_right gd 4
        rw [hr] at v
        exact (Nat.dvd_add_left gh).mp v
      exact Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd gp gd : h.gcd D ∣ 1)
    exact (ch.of_dvd_right dd).symm.dvd_of_dvd_mul_left tot
  obtain ⟨b,hb⟩ := dn
  obtain ⟨k,hk⟩ := dd
  refine ⟨a,k,ad,⟨d,by rw [mul_comm]; exact hk⟩,b,?_⟩
  apply Nat.eq_of_mul_eq_mul_right dv
  rw [hk,hb] at e
  calc
    (a+p*k)*d = a*d+p*(d*k) := by ring
    _ = h*(d*b) := e.symm
    _ = h*b*d := by ring

/-- A large prime shift forces an actual companion hit at a smaller shift
    of the opposite Jacobi sign. The companion is allowed to be composite. -/
theorem companionCandidate (hp : p.Prime) (pp : p%4=1) (oq : Odd q)
    (row : 4*N=p+q) (hit : Candidate p q) :
    ∃ h D : ℕ, 0 < h ∧ h < p ∧ h%4=3 ∧ 4*D=p+h ∧ Pair p h D ∧
      J((p:ℤ) | q) * J((p:ℤ) | h) = -1 := by
  obtain ⟨D,a,d,lo,hi,ad,dd,eq⟩ := hit
  let h := 4*D-p
  have hr : 4*D=p+h := by unfold h; omega
  have mh : h%4=3 := by omega
  have lt : h < p := by omega
  have hpos : 0 < h := by omega
  have co : Nat.Coprime p h := hp.coprime_iff_not_dvd.mpr (fun bad =>
    Nat.not_le_of_lt lt (Nat.le_of_dvd hpos bad))
  refine ⟨h,D,hpos,lt,mh,hr,?_,opposite pp oq mh co hr ad dd eq⟩
  exact twin hp row lo hi ad dd eq

theorem companion (hp : p.Prime) (pp : p%4=1) (hq : q.Prime)
    (row : 4*N=p+q) (large : 3*p ≤ q) (hit : Pair p q N) :
    ∃ h D : ℕ, 0 < h ∧ h < p ∧ h%4=3 ∧ 4*D=p+h ∧ Pair p h D ∧
      J((p:ℤ) | q) * J((p:ℤ) | h) = -1 :=
  companionCandidate hp pp (Nat.odd_iff.mpr (by omega)) row
    (forward hp.pos hq row large hit)

#check companion
#print axioms twin
#print axioms companionCandidate
#print axioms companion
end DualSign
