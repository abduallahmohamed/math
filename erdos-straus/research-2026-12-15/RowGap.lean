import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RowGap

private theorem step {p A B C D Q k : ℤ}
    (hp : 0 < p) (hp4 : p % 4 = 1) (hA : 0 < A) (hab : A ≤ B)
    (hC : 0 < C) (hD : 0 < D) (hq : 3 ≤ Q)
    (hs : A+B = C*Q) (hr : 4*D*A*B = p*Q+1) (hu : k*p ≤ C*Q) :
    ∃ r a b q : ℤ, r < p ∧ r % 4 = 1 ∧ 3 ≤ q ∧ a+b = C*q ∧
      4*D*a*b = r*q+1 ∧ C*q-k*r = C*Q-k*p := by
  let d := 4*A*C*D-p
  have hdq : d*Q = 4*D*A*A+1 := by
    dsimp [d]
    nlinarith only [hr, congrArg (fun z : ℤ => 4*D*A*z) hs]
  have hdb : d*B = p*A+C := by
    dsimp [d]
    nlinarith only [congrArg (fun z : ℤ => C*z) hr, congrArg (fun z : ℤ => p*z) hs]
  have hd : 0 < d := by
    by_contra! h
    nlinarith only [hdb, hC, mul_pos hp hA,
      mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ B by omega)]
  have hd4 : d % 4 = 3 := by
    have : d = 4*(A*C*D)-p := by dsimp [d]; ring
    omega
  have hlt : d ≤ p := by
    have hc : C < B := by nlinarith [mul_nonneg hC.le (show 0 ≤ Q-3 by omega)]
    by_contra! h
    nlinarith only [hdb,hc,mul_nonneg (show 0 ≤ d-p-1 by omega) (show 0 ≤ B by omega),
                   mul_nonneg hp.le (show 0 ≤ B-A by omega)]
  have hdel : 2 ≤ p-d := by omega
  have bound : p+d < (p-d)*(d*Q-1) := by
    nlinarith only [mul_nonneg (show 0 ≤ p-d-2 by omega) (show 0 ≤ 3*d-2 by omega),
      mul_nonneg (mul_nonneg (show 0 ≤ p-d by omega) hd.le) (show 0 ≤ Q-3 by omega), (show 3 ≤ d by omega)]
  have hc : C < (p-d)*A := by
    have he : C*(d*Q-1) = A*(p+d) := by
      rw [hdq]; dsimp [d]; ring
    by_contra! h
    nlinarith only [he, mul_le_mul_of_nonneg_right h
      (show 0 ≤ d*Q-1 by nlinarith [hd,hq]), mul_lt_mul_of_pos_left bound hA]
  have hx : k*d < 2*A := by
    by_contra! h
    nlinarith only [hdb,hc,mul_le_mul_of_nonneg_left h hp.le,
                    mul_le_mul_of_nonneg_left (show k*p ≤ A+B by omega) hd.le]
  let a := k*d-A
  let q := Q+4*(D*k*(a-A))
  let r := p+4*(C*D*(a-A))
  have hq' : d*q = 4*D*a*a+1 := by
    dsimp [q,a]; nlinarith only [hdq]
  have hqp : 0 < q := by
    by_contra! h
    nlinarith only [hq',mul_nonpos_of_nonneg_of_nonpos hd.le h, mul_nonneg hD.le (sq_nonneg a)]
  have hdec : r < p := by
    have hl : a-A < 0 := by dsimp [a]; omega
    have := mul_neg_of_pos_of_neg (mul_pos hC hD) hl
    dsimp [r]; omega
  refine ⟨r,a,C*q-a,q,hdec,?_,?_,by ring,?_,?_⟩
  · dsimp [r]; omega
  · have hqmod : Q % 4 = 3 := by
      have hm : (4*(D*A*B)-1) = (p-1)*Q+Q := by nlinarith only [hr]
      have hh : p-1 = 4*(p/4) := by omega
      rw [hh] at hm
      have : 4*(D*A*B)-1 = 4*(p/4*Q)+Q := by nlinarith only [hm]
      omega
    dsimp [q]; omega
  · have hr' : r = 4*a*C*D-d := by dsimp [r,d]; ring
    rw [hr']; nlinarith only [hq']
  · dsimp [q,r]; ring

private theorem aux (n : ℕ) (p A B C D Q k : ℤ)
    (hn : p ≤ (n : ℤ)) (hp4 : p % 4 = 1)
    (hC : 0 < C) (hD : 0 < D) (hq : 3 ≤ Q)
    (hs : A+B = C*Q) (hr : 4*D*A*B = p*Q+1) (hk : 0 < k) (hu : k*p ≤ C*Q) :
    4*k*C*D+3*(C+k) ≤ C*Q-k*p := by
  induction n using Nat.strong_induction_on generalizing p A B Q with
  | ind n ih =>
    by_cases hp : 0 < p
    · have hpab : 0 < A*B := by
        by_contra! h
        nlinarith only [hr,mul_nonpos_of_nonneg_of_nonpos hD.le h,
                        mul_pos hp (show 0 < Q by omega)]
      have hsum : 0 < A+B := by rw [hs]; exact mul_pos hC (by omega)
      have hab : 0 < A ∧ 0 < B := by
        rcases (mul_pos_iff.mp hpab) with h | h <;> omega
      have H : ∃ r a b q : ℤ, r < p ∧ r % 4 = 1 ∧ 3 ≤ q ∧ a+b = C*q ∧
          4*D*a*b = r*q+1 ∧ C*q-k*r = C*Q-k*p := by
        rcases le_total A B with h | h
        · exact step hp hp4 hab.1 h hC hD hq hs hr hu
        · exact step hp hp4 hab.2 h hC hD hq (by omega)
            (show 4*D*B*A = p*Q+1 by nlinarith only [hr]) hu
      obtain ⟨r,a,b,q,h1,h2,h3,h4,h5,h6⟩ := H
      rw [← h6]
      exact ih (n-1) (by omega) r a b q (by omega) h2 h3 h4 h5 (by omega)
    · have hpab : A*B < 0 := by
        by_contra! h
        nlinarith only [hr,mul_nonneg hD.le h,
           mul_nonneg (show 0 ≤ -p-3 by omega) (show 0 ≤ Q by omega), hq]
      have hab : (A+1)*(B+1) ≤ 0 := by
        rcases (mul_neg_iff.mp hpab) with h | h
        · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      have hb : p < -4*(C*D) := by
        by_contra! h
        nlinarith only [hr, hD, mul_nonpos_of_nonneg_of_nonpos hD.le hab,
          congrArg (fun z : ℤ => D*z) hs, mul_le_mul_of_nonneg_right h (show 0 ≤ Q by omega)]
      nlinarith only [mul_le_mul_of_nonneg_left (show p ≤ -4*(C*D)-3 by omega) hk.le,
                      mul_le_mul_of_nonneg_left hq hC.le]

/-- A gap above every positive multiple of the input in family 2. -/
theorem gap (p A B C D Q k : ℤ)
    (hp : 0 < p) (hp4 : p % 4 = 1)
    (hC : 0 < C) (hD : 0 < D) (hq : 3 ≤ Q)
    (hs : A+B = C*Q) (hr : 4*A*B*D = p*Q+1) (hk : 0 < k) (hu : k*p ≤ C*Q) :
    4*k*C*D+3*(C+k) ≤ C*Q-k*p := by
  exact aux p.toNat p A B C D Q k (by omega) hp4 hC hD hq hs
    (by nlinarith only [hr]) hk hu

/-- No multiple of 2p+25 is the sum of the two factors when CD ≥ 3. -/
theorem excludes_sum (p A B C D Q : ℤ)
    (hp : 0 < p) (hp4 : p % 4 = 1)
    (hC : 0 < C) (hD : 0 < D) (hq : 3 ≤ Q) (hcd : 3 ≤ C*D)
    (hs : A+B = C*Q) (hr : 4*A*B*D = p*Q+1) :
    ¬ (2*p+25 ∣ A+B) := by
  rintro ⟨j,hj⟩
  have hjp : 0 < j := by
    by_contra! h
    nlinarith only [hj, hs, mul_pos hC (show 0 < Q by omega),
                    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*p+25 by omega) h]
  have h := gap p A B C D Q (2*j) hp hp4 hC hD hq hs hr (by omega)
                (by nlinarith only [hs,hj,hjp])
  nlinarith only [h, hs, hj, hjp, hC, mul_le_mul_of_nonneg_left hcd hjp.le]

#print axioms gap
#check gap
#print axioms excludes_sum
#check excludes_sum
end RowGap
