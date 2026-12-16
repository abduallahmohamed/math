import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharedBound

/-- A bound for every positive row, with no divisibility assumptions on A. -/
theorem small_sum (p L A B C D : ℤ) (hp : p = 24*L+1) (hl : 17 ≤ L)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 13 ≤ D)
    (hr : (4*A*C*D-p)*B = A*p+C) (hsize : L ≤ A*C) :
    B+C < L := by
  have h1 : 27*A*C < 4*A*C*D-p := by
    nlinarith only [mul_le_mul_of_nonneg_left hd (mul_pos ha hc).le, hp, hl, hsize]
  have h2 := mul_lt_mul_of_pos_right h1 hb
  have h3 : C ≤ A*B*C := by
    have h4 : 1 ≤ A*B := mul_pos ha hb
    nlinarith only [mul_le_mul_of_nonneg_right h4 hc.le]
  have h5 : 26*B*C < p := by
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le, h2, hr, h3]
  have h6 : B+C ≤ B*C+1 := by
    nlinarith only [mul_nonneg (show 0 ≤ B-1 by omega) (show 0 ≤ C-1 by omega)]
  linarith only [hp,hl,h5,h6]

theorem first_label (p q x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : q ≤ x+y) (he : 4*x*y*z=p+q) : 3*q ≤ p+4 := by
  have hxy : x+y ≤ x*y+1 := by
    nlinarith only [mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ y-1 by omega)]
  nlinarith only [hs, he, hxy,
    mul_nonneg (mul_pos hx hy).le (show 0 ≤ z-1 by omega)]

theorem no_multiple (A F D : ℤ) (ha : 0 < A) (hf : 0 < F) (hd : 0 < D) :
    A+F < 4*A*F*D-1 := by
  have h : A+F ≤ A*F+1 := by
    nlinarith only [mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ F-1 by omega)]
  nlinarith only [h, mul_pos ha hf,
    mul_nonneg (mul_pos ha hf).le (show 0 ≤ D-1 by omega)]

#print axioms small_sum
#check small_sum
#print axioms first_label
#check first_label
#print axioms no_multiple
#check no_multiple
end SharedBound
