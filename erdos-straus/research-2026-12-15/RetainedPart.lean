import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Arithmetic part of the retained-factor bound. The inputs here are the
   signed-displacement cases, after the number-theoretic reductions. -/
namespace RetainedPart

theorem positive_move (H L i Q : ℤ)
    (hH : 3 ≤ H) (hi : 1 ≤ i) (hiH : i < H)
    (hsize : 2 * L ≤ H + i)
    (hrow : 2 * L * (i * Q + 1) ≤ (H + i)^2) :
    2 * L * (Q + 1) ≤ (H + 1)^2 := by
  have gap : 0 ≤ H^2 - 2*L - i := by
    nlinarith [mul_nonneg (show 0 ≤ H-1 by omega) (show 0 ≤ H-2 by omega)]
  have scaled : 0 ≤ i * ((H+1)^2 - 2*L*(Q+1)) := by
    nlinarith only [hrow, mul_nonneg (show 0 ≤ i-1 by omega) gap]
  by_contra! h
  exact (not_lt_of_ge scaled) (mul_neg_of_pos_of_neg (by omega) (by linarith))

theorem large_move (H L i Q : ℤ)
    (hi : 3 ≤ i) (hiH : i ≤ H - 2)
    (hsize : 2 * L ≤ H + i)
    (hrow : 2 * L * (i * Q + 1) ≤ (H + i)^2) :
    2 * L * (3 * Q + 1) ≤ (H + 3)^2 := by
  have gap : 0 ≤ H^2 - 2*L - 3*i := by
    nlinarith [mul_nonneg (show 0 ≤ H-2 by omega) (show 0 ≤ H-3 by omega)]
  have scaled : 0 ≤ i * ((H+3)^2 - 2*L*(3*Q+1)) := by
    nlinarith only [hrow, mul_nonneg (show 0 ≤ i-3 by omega) gap]
  by_contra! h
  exact (not_lt_of_ge scaled) (mul_neg_of_pos_of_neg (by omega) (by linarith))

theorem retained (H L g t : ℤ) (hg : 1 ≤ g) (hL : 1 ≤ L)
    (cases : (∃ Q : ℤ, 2*t+1 ≤ (2*g-1)*Q ∧ 2*L*(Q+1) ≤ (H+1)^2) ∨
             (t < g ∧ 4*L ≤ (H+1)^2)) :
    2*L*(2*t+2*g) ≤ (2*g-1)*(H+1)^2 := by
  rcases cases with ⟨Q, hq, hb⟩ | ⟨ht,hb⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*L by omega),
                    mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*g-1 by omega)]
  · nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*g-1 by omega),
               mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ g-t-1 by omega)]

private theorem small_factor (a j k g : ℤ) (ha : 1 ≤ a) (hj : j < 0)
    (hk : 1 ≤ k) (he : k = 2*g+j*a) : a ≤ 2*g-1 := by
  nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ -j-1 by omega)]

private theorem lower (a b Q g t j k : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hg : 1 ≤ g) (ht : 1 ≤ t) (hq : 1 ≤ Q) (hj : j ≠ 0)
    (hk : 1 ≤ k) (he : k = 2*g+j*a)
    (hres : a*Q = 1+2*t*k) (hqj : Q = b+2*t*j) :
    2*t+1 ≤ (2*g-1)*Q := by
  rcases lt_or_gt_of_ne hj with hn | hp
  · have hs := small_factor a j k g ha hn hk he
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ Q by omega),
               mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ k-1 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ g-1 by omega) (show 0 ≤ Q by omega),
               mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ j-1 by omega)]

theorem displacement_bound (a b d Q H L g t i j k h : ℤ)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (hd : 1 ≤ d) (hq : 1 ≤ Q)
    (hg : 1 ≤ g) (ht : 1 ≤ t) (hH : 3 ≤ H) (hL : 1 ≤ L)
    (hi : i ≠ 0) (hj : j ≠ 0) (hiH : i < H) (hsize : 2*L ≤ H+i)
    (hab : a*b = 4*g*t+1) (hdi : d = a+2*t*i) (hqj : Q = b+2*t*j)
    (hprod : L*(d*Q-1) ≤ t*(H+i)^2)
    (he : k = 2*g+j*a) (hf : h = 2*g+i*b) :
    2*L*(2*t+2*g) ≤ (2*g-1)*(H+1)^2 := by
  have hak : a*Q = 1+2*t*k := by
    rw [hqj,he]
    nlinarith only [hab]
  have hbh : b*d = 1+2*t*h := by
    rw [hdi,hf]
    nlinarith only [hab]
  have hk : 1 ≤ k := by
    by_contra! hc
    have h1 : a*Q ≥ 5 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by omega)
               (show k ≤ 0 by omega)]
  have hh : 1 ≤ h := by
    by_contra! hc
    have h1 : b*d ≥ 5 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by omega)
               (show h ≤ 0 by omega)]
  have ht0 : 0 < t := by omega
  apply retained H L g t hg hL
  rcases lt_or_gt_of_ne hi with ni | pi
  · rcases lt_or_gt_of_ne hj with nj | pj
    · right
      have asmall := small_factor a j k g (by omega) nj hk he
      have bsmall := small_factor b i h g (by omega) ni hh hf
      constructor
      · by_contra! hgt
        nlinarith [mul_le_mul asmall bsmall (by omega) (by omega)]
      · nlinarith
    · left
      refine ⟨d, lower b a d g t i h (by omega) (by omega) hg ht hd hi hh hf hbh hdi, ?_⟩
      have eq : d*Q-1 = 2*t*(j*d+h) := by rw [hqj]; nlinarith only [hbh]
      rw [eq] at hprod
      have sub : 2*L*(j*d+h) ≤ (H+i)^2 := by
        apply le_of_mul_le_mul_left _ ht0
        nlinarith only [hprod]
      have : d+1 ≤ j*d+h := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2*L by omega)]
  · left
    refine ⟨Q, lower a b Q g t j k (by omega) (by omega) hg ht hq hj hk he hak hqj, ?_⟩
    have eq : d*Q-1 = 2*t*(i*Q+k) := by rw [hdi]; nlinarith only [hak]
    rw [eq] at hprod
    apply positive_move H L i Q hH pi hiH hsize
    apply le_of_mul_le_mul_left _ ht0
    nlinarith only [hprod, mul_nonneg (show 0 ≤ t*L by nlinarith)
                                     (show 0 ≤ k-1 by omega)]

/-- Application with a fixed common odd divisor t. The modular hypotheses
are given as nonzero signed lifts of the two residues. -/
theorem row_bound (p a b d Q A C K L g t i j : ℤ)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (hd : 1 ≤ d) (hq : 1 ≤ Q)
    (hg : 1 ≤ g) (ht : 1 ≤ t) (hK : 3 ≤ K) (hL : 1 ≤ L)
    (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hi : i ≠ 0) (hj : j ≠ 0) (hsort : d ≤ p)
    (hp : p = 2*g*t*K-a) (hab : a*b = 4*g*t+1)
    (hdi : d = a+2*t*i) (hqj : Q = b+2*t*j)
    (hden : p+d = 4*A*C*t*L) (hrow : d*Q = 4*A^2*t*L+1) :
    2*L*(2*t+2*g) ≤ (2*g-1)*(K*g+1)^2 := by
  have hH : 3 ≤ K*g := by nlinarith
  have ht0 : 0 < t := by omega
  have hiH : i < K*g := by
    apply lt_of_mul_lt_mul_left _ ht0.le
    nlinarith only [hsort, hp, hdi, ha]
  have heq : K*g+i = 2*L*A*C := by
    apply mul_left_cancel₀ (show 2*t ≠ 0 by omega)
    nlinarith only [hden, hp, hdi]
  have hsize : 2*L ≤ K*g+i := by
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ A*C by nlinarith)
                (show 0 ≤ L by omega)]
  have hprod : L*(d*Q-1) ≤ t*(K*g+i)^2 := by
    rw [hrow, heq]
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ C^2 by nlinarith)
      (show 0 ≤ t*(2*L*A)^2 from mul_nonneg ht0.le (sq_nonneg _))
    nlinarith only [hm]
  exact displacement_bound a b d Q (K*g) L g t i j (2*g+j*a) (2*g+i*b)
    ha hb hd hq hg ht hH hL hi hj hiH hsize hab hdi hqj hprod rfl rfl

#print axioms row_bound
#print axioms displacement_bound
#print axioms positive_move
#print axioms large_move
#print axioms retained
end RetainedPart
