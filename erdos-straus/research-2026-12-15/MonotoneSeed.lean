import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MonotoneSeed

theorem terminal (p d q n m h : ℤ) (hn : 4*n = p+d)
    (hm : m=q*n-h) (hh : 4*h=d*q-1) :
    h ∣ n*n ↔ h ∣ n*m := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨q*k-n, ?_⟩
    rw [hm]
    nlinarith only [congrArg (fun t : ℤ => q*t) hk]
  · rintro ⟨k,hk⟩
    refine ⟨d*k-p*n, ?_⟩
    rw [hm] at hk
    nlinarith only [congrArg (fun t : ℤ => d*t) hk,
      congrArg (fun t : ℤ => t*n*n) hh, congrArg (fun t : ℤ => t*h*n) hn]

theorem decrease (d q r t h hpre : ℤ) (hd : 0 < d) (hq : 0 < q)
    (hr : 0 < r) (ht : 0 < t) (hh : 4*h=d*q-1)
    (hpre' : 4*hpre=(d+4*r)*(q+4*r*t)-1) : h < hpre := by
  nlinarith only [hh,hpre',mul_pos hr hq,mul_pos (mul_pos hr hd) ht,
    mul_pos (mul_pos hr hr) ht]

/-- At a target whose coordinates are 3 and 0 modulo 4, each
    coordinate needs at most one shift by 4r to reach the even grid. -/
theorem lift (u v r : ℤ) (hu : u%4=3) (hv : v%4=0) (hr : r%2=1) :
    ∃ a b : ℤ, (a=0 ∨ a=4*r) ∧ (b=0 ∨ b=4*r) ∧
      (u+a)%8=7 ∧ (v+b)%8=0 := by
  by_cases hu' : u%8=7
  · by_cases hv' : v%8=0
    · exact ⟨0,0, by omega⟩
    · exact ⟨0,4*r, by omega⟩
  · by_cases hv' : v%8=0
    · exact ⟨4*r,0, by omega⟩
    · exact ⟨4*r,4*r, by omega⟩

theorem offsets (u v s t : ℤ) (hu : u%8=7) (hv : v%8=0)
    (hs : s%8=7) (ht : t%8=0) (hus : u≤s) (hvt : v≤t) :
    ∃ i j : ℤ, 0≤i ∧ 0≤j ∧ s+t-(u+v)=8*i+8*j ∧
      s+2*t-(u+2*v)=8*i+16*j := by
  exact ⟨(s-u)/8,(t-v)/8,by omega⟩

#print axioms terminal
#print axioms decrease
#print axioms lift
#print axioms offsets
end MonotoneSeed

namespace MonotoneSeed

/-- Multiplied by three to clear the last denominator in the bound for V. -/
theorem boundary (n r z : ℚ) (hr : 0 < r) (hz : 3*r*z = 4*n^2 + r) :
    4*(n+r)^2 + 1 < (3+4*r)*(z+4*r) := by
  have hn : 1 ≤ 3*z := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h hr, sq_nonneg n]
  nlinarith only [hz, hr, hn, sq_nonneg (n-3*r)]

/-- The exterior H > N² is invariant under reverse moves of slope at least one. -/
theorem exterior (p d v a b : ℤ) (hd : 0 < d) (ha : 0 < a) (hb : 0 ≤ b)
    (h : (p+d)^2 + 4 < 4*d*(d+v)) :
    (p+(d+a))^2 + 4 < 4*(d+a)*(d+a+(v+b)) := by
  have hpos : 0 < 3*d+2*v-p := by
    by_contra! he
    nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos hd.le he, sq_nonneg p, sq_nonneg d]
  nlinarith only [h, mul_pos ha hpos, sq_nonneg a, mul_nonneg (add_pos hd ha).le hb]

theorem strict_error (n r hpre h : ℤ) (hn : 0 < n) (hr : 0 < r) (hh : 0 < h)
    (he : (n+r)^2 < hpre) : n^2 % h < (n+r)^2 % hpre := by
  rw [Int.emod_eq_of_lt (sq_nonneg _) he]
  have hu : n^2 % h ≤ n^2 := by
    rw [Int.emod_def]
    exact sub_le_self _ (mul_nonneg hh.le (Int.ediv_nonneg (sq_nonneg _) hh.le))
  nlinarith only [hu, mul_pos hn hr, sq_nonneg r]

#print axioms boundary
#print axioms exterior
#print axioms strict_error
end MonotoneSeed
