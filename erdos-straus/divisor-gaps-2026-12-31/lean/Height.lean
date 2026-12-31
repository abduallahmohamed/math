import DualSign
import Mathlib.Tactic.NormNum.LegendreSymbol

open scoped NumberTheorySymbols
namespace DualSign
open ShiftRange
variable {p q h D a d H v N : ℕ}

theorem negative (pp : p%4=1) (oq : Odd q) (oh : Odd h)
    (sign : J((p:ℤ) | q) * J((p:ℤ) | h) = -1)
    (norm : q*h=p^2+4*a*d) : J(((a*d:ℕ):ℤ) | p) = -1 := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have cong : (q:ℤ)*h ≡ 4*((a*d:ℕ):ℤ) [ZMOD p] := by
    have eq : (q:ℤ)*h = (p:ℤ)^2+4*a*d := by exact_mod_cast norm
    rw [eq,Int.modEq_iff_dvd]
    exact ⟨-(p:ℤ),by push_cast; ring⟩
  rwa [jacobiSym.quadratic_reciprocity_one_mod_four pp oq,
      jacobiSym.quadratic_reciprocity_one_mod_four pp oh,
      ← jacobiSym.mul_left,jacobiSym.mod_left' cong,
      jacobiSym.mul_left,jacobiSym.at_four op,one_mul] at sign

theorem sandwich (co : p.Coprime D) (dp : 0 < D) (ad : a ∣ D) (dd : d ∣ D)
    (neg : J(((a*d:ℕ):ℤ) | p) = -1)
    (least : ∀ m : ℕ, 0 < m → J((m:ℤ) | p) = -1 → v ≤ m) :
    v ≤ a*d ∧ v*(a*d) ≤ D^2 := by
  have pos := Nat.mul_pos (Nat.pos_of_dvd_of_pos ad dp) (Nat.pos_of_dvd_of_pos dd dp)
  refine ⟨least _ pos neg,?_⟩
  obtain ⟨k,e⟩ := (show a*d ∣ D^2 by rw [sq]; exact Nat.mul_dvd_mul ad dd)
  have kp : 0 < k := by
    by_contra! z
    have h := Nat.pow_pos dp (n := 2)
    rw [e,show k=0 by omega,mul_zero] at h
    omega
  have ns := jacobiSym.sq_one' (show (D:ℤ).gcd p = 1 by
    rw [Int.gcd_natCast_natCast]; exact co.symm)
  have ec : (D:ℤ)^2 = ((a*d:ℕ):ℤ)*k := by exact_mod_cast e
  rw [ec,jacobiSym.mul_left,neg,neg_one_mul] at ns
  have le := least k kp (by omega)
  rw [e,mul_comm (a*d)]
  exact Nat.mul_le_mul_right _ le

theorem height (hpos : 0 < h) (hp : h ≤ p) (small : H ≤ h) (hr : 4*D=p+h)
    (norm : q*h=p^2+4*a*d) (tight : v*(a*d) ≤ D^2) :
    4*H*v*q ≤ 4*v*p^2+(p+H)^2 := by
  have b : 4*v*(q*h) ≤ 4*v*p^2+(p+h)^2 := by
    rw [norm,← hr]
    nlinarith
  have pos : 0 ≤ (4*(v:ℤ)+1)*p^2-(H:ℤ)*h := by
    have z : (H:ℤ)*h ≤ (p:ℤ)*p := by exact_mod_cast Nat.mul_le_mul (small.trans hp) hp
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (sq_nonneg (p:ℤ))]
  have diff := mul_nonneg (sub_nonneg.mpr (show (H:ℤ) ≤ h by exact_mod_cast small)) pos
  have z : H*(4*v*p^2+(p+h)^2) ≤ h*(4*v*p^2+(p+H)^2) := by
    zify
    linarith
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    h*(4*H*v*q) = H*(4*v*(q*h)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left H b).trans z

/-- H needs to control only smaller shifts with the opposite sign, including composite shifts. -/
theorem cutoff (hp : p.Prime) (pp : p%4=1) (hq : q.Prime)
    (row : 4*N=p+q) (large : 3*p ≤ q) (hit : Pair p q N)
    (least : ∀ m : ℕ, 0 < m → J((m:ℤ) | p) = -1 → v ≤ m)
    (small : ∀ h D : ℕ, 0 < h → h < p → h%4=3 → 4*D=p+h → Pair p h D →
      J((p:ℤ) | q)*J((p:ℤ) | h) = -1 → H ≤ h) :
    4*H*v*q ≤ 4*v*p^2+(p+H)^2 := by
  obtain ⟨D,a,d,lo,hi,ad,dd,eq⟩ := forward hp.pos hq row large hit
  let h := 4*D-p
  have hr : 4*D=p+h := by unfold h; omega
  have mh : h%4=3 := by omega
  have lt : h < p := by omega
  have hpos : 0 < h := by omega
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  have cop : p.Coprime D := hp.coprime_iff_not_dvd.mpr (fun x => by
    have := Nat.le_of_dvd (by omega : 0 < D) x; omega)
  have co := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ h from fun x =>
    Nat.not_le_of_lt lt (Nat.le_of_dvd hpos x))
  have sign := opposite pp oq mh co hr ad dd eq
  have neg := negative pp oq (Nat.odd_iff.mpr (by omega : h%2=1)) sign eq
  have cap := (sandwich cop (by omega) ad dd neg least).2
  apply height hpos lt.le _ hr eq cap
  apply small h D hpos lt mh hr _ sign
  exact twin hp row lo hi ad dd eq

#check cutoff
#print axioms negative
#print axioms sandwich
#print axioms height
#print axioms cutoff
end DualSign

namespace DualSign
open ShiftRange Finset

theorem paired3361 :
    Pair 3361 18859 5555 ∧ Pair 3361 599 990 ∧
    J(3361 | 18859) * J(3361 | 599) = -1 := by
  refine ⟨⟨1,101,by decide,by decide,by decide⟩,⟨1,18,by decide,by decide,by decide⟩,?_⟩
  exact opposite (p := 3361) (q := 18859) (h := 599) (D := 990) (a := 1) (d := 55)
    (by decide) ⟨9429,rfl⟩ (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide)

/-- Opposite signs and the norm identity do not force divisibility. -/
theorem insufficient :
    127*7=29^2+4*12 ∧ 4*9=29+7 ∧ ¬12 ∣ (9:ℕ)^2 ∧
    J(29 | 127)*J(29 | 7) = -1 ∧ ¬ Pair 29 127 39 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · norm_num
  rintro ⟨a,b,ha,hb,h⟩
  have c : ∀ x ∈ range 40, x ∣ 39 → ∀ y ∈ range 40, y ∣ 39 → ¬127 ∣ x+29*y := by
    decide +kernel
  exact c a (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) ha))) ha
    b (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hb))) hb h

#print axioms paired3361
#print axioms insufficient
end DualSign
