import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PrefixExit

theorem large_u (p x d u b : ℤ) (hu : 0 < u) (hb : 0 < b) (hd : d < p)
    (hs : 3*b ≤ u) (hp : 0 < p) (hx : x*u = d*u+(p+d)*b) : 3*x < 5*p := by
  by_contra! he
  nlinarith only [mul_lt_mul_of_pos_right hd hu, mul_lt_mul_of_pos_right hd hb,
    mul_le_mul_of_nonneg_left hs hp.le, mul_le_mul_of_nonneg_right he hu.le, hx]

theorem upper_interval (p x d q u b r k : ℤ)
    (hr : 0 < r) (hq : 3 ≤ q) (hd : d < p) (hx : p < x)
    (hp : p*q = 4*r*(u*q-k)-1) (hdq : d*q = 4*r*k+1)
    (hpos : x = d+4*r*b) : (u-b)*q < 2*k ∧ 2*k < u*q := by
  have hq' : 0 < q := by omega
  have h1 := mul_le_mul_of_nonneg_right (show p+1 ≤ x by omega) hq'.le
  have h2 := mul_lt_mul_of_pos_right hd hq'
  constructor
  · by_contra! h
    nlinarith only [hp,hdq,h1,hq,congrArg (fun z : ℤ => z*q) hpos,
      mul_le_mul_of_nonneg_left h hr.le]
  · by_contra! h
    nlinarith only [hp,hdq,h2,mul_le_mul_of_nonneg_left h hr.le]

theorem pattern_bound (u b m : ℤ) (hb : b=1 ∨ b=2)
    (hu : b+2 ≤ u) (h : (u-b)*m < 2*b*u) : m < 8 := by
  by_contra! hn
  have h1 := mul_le_mul_of_nonneg_left hn (show 0 ≤ u-b by omega)
  rcases hb with h2 | h2 <;> subst b <;> omega

theorem q_bound (p c q z v : ℤ) (hv : 1 ≤ v) (ht : 0 < c^2*q^2-z^2)
    (he : v*(c^2*q^2-z^2)=p*z^2+c^2*q) : c^2*q*(q-1) ≤ z^2*(p+1) := by
  nlinarith only [he,mul_le_mul_of_nonneg_right hv ht.le]

#print axioms large_u
#print axioms upper_interval
#print axioms pattern_bound
#print axioms q_bound
end PrefixExit
