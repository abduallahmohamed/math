import Class121

namespace FamilyExits
open Class121

/-- Turn one progression into positive denominators. -/
theorem fixed (p n d q h k : ℤ) (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    (hh : 0 < h) (hd4 : d % 4 = 3) (he : 4*h = d*q-1)
    (hk : n^2 = h*k) (row : 4*n ∣ p+d) : Solved p := by
  obtain ⟨t, ht⟩ := row
  refine cert p d q (n*t) h (k*t^2) hp hd hq hh hd4 ?_ he ?_
  · rw [ht]
    ring
  · rw [mul_pow, hk]
    ring

/-- Eleven sufficient conditions. These are alternatives, not an exhaustive partition. -/
def Extra (p : ℤ) : Prop :=
  4*5544 ∣ p+383 ∨
  4*5016 ∣ p+27311 ∨
  4*594 ∣ p+383 ∨
  4*151470 ∣ p+171719 ∨
  4*188100 ∣ p+1439 ∨
  4*1078 ∣ p+999 ∨
  4*3234 ∣ p+383 ∨
  4*121 ∣ p+75 ∨
  4*5082 ∣ p+383 ∨
  4*242 ∣ p+31 ∨
  4*59774 ∣ p+911

theorem extra_solved (p : ℤ) (hp : 0 < p) (row : Extra p) : Solved p := by
  unfold Extra at row
  rcases row with r | r | r | r | r | r | r | r | r | r | r
  · exact fixed p 5544 383 14591 1397088 22 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 5016 27311 335 2287296 11 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 594 383 335 32076 11 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 151470 171719 3239 139049460 165 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 188100 1439 8940959 3216510000 11 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 1078 999 423 105644 11 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 3234 383 1655 158466 66 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 121 75 71 1331 11 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 5082 383 3503 335412 77 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 242 31 687 5324 11 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r
  · exact fixed p 59774 911 2887 657514 5434 hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) r

theorem family121 (p : ℤ) (hp : 0 < p) (a : p%840 = 121)
    (r : (p%13=2 ∨ p%13=5 ∨ p%13=6 ∨ p%13=7 ∨ p%13=8 ∨ p%13=11) ∨ Extra p) :
    Solved p := by
  rcases r with h | h
  · exact nonsquare13 p hp a h
  · exact extra_solved p hp h

example : Extra 112819610511841 := by unfold Extra; decide
example : ¬Extra 121 := by unfold Extra; decide

/-- Two alternating certificates cover every lift of this progression. -/
theorem alternating (p : ℤ) (hp : 0 < p) (r : p % 210672 = 32881) : Solved p := by
  apply extra_solved p hp
  unfold Extra
  let t := p / 210672
  have e : p = 32881 + 210672*t := by unfold t; omega
  rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with h | h
  · exact Or.inr (Or.inl ⟨3 + 21*(t/2), by omega⟩)
  · exact Or.inl ⟨11 + 19*(t/2), by omega⟩

theorem closedBase (p : ℤ) (hp : 0 < p) (r : p % 232792560 = 175944001) :
    Solved p := by
  apply alternating p hp
  omega

#print axioms family121
#print axioms closedBase
end FamilyExits
