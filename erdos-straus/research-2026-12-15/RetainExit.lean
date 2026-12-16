import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RetainExit

-- q is below one period. The assumption Q ≠ q is supplied by the earlier miss.
theorem period (t q Q f k z : ℤ)
    (ht : 0 < t) (hq : q < 4*t) (hQ : 0 < Q) (hne : Q ≠ q)
    (hfq : f*q = 4*t*z+1) (hfQ : f*Q = 4*t*k+1) :
    ∃ L : ℤ, 1 ≤ L ∧ Q = q+4*t*L ∧ k = z+f*L := by
  let L := q*k-z*Q
  have eq : Q = q+4*t*L := by
    dsimp [L]
    nlinarith only [congrArg (fun x : ℤ => x*Q) hfq, congrArg (fun x : ℤ => x*q) hfQ]
  have pos : 1 ≤ L := by
    by_contra! h
    have h0 : L ≤ 0 := by omega
    rcases lt_or_eq_of_le h0 with hneg | heq
    · nlinarith only [eq, hq, hQ,
        mul_le_mul_of_nonneg_left (show L ≤ -1 by omega) ht.le]
    · rw [heq] at eq
      omega
  refine ⟨L,pos,eq,?_⟩
  dsimp [L]
  nlinarith only [congrArg (fun x : ℤ => x*k) hfq, congrArg (fun x : ℤ => x*z) hfQ]

theorem strong (L f u k z : ℤ) (hp : 1 ≤ L) (hf : 0 < f)
    (hk : k = z+f*L) (hu : k ≤ u^2) : f+z ≤ u^2 := by
  nlinarith only [hk,hu,mul_le_mul_of_nonneg_left hp hf.le]

theorem loose (L f t q j z : ℤ) (hf : 0 < f) (hj : 0 < j)
    (hk : t*j = z+f*L) (hq : f*q = 4*t*z+1) :
    f * (q*j-4*z*L) = 4*z^2+j ∧ f ≤ 4*z^2+j := by
  have eq : f * (q*j-4*z*L) = 4*z^2+j := by
    nlinarith only [congrArg (fun x : ℤ => x*j) hq, congrArg (fun x : ℤ => x*z) hk]
  have pos : 0 < f * (q*j-4*z*L) := by
    rw [eq]
    nlinarith [sq_nonneg z]
  have h1 : 1 ≤ q*j-4*z*L := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hf.le (show q*j-4*z*L ≤ 0 by omega))) pos
  exact ⟨eq, by nlinarith only [eq,mul_le_mul_of_nonneg_left h1 hf.le]⟩

#print axioms period
#print axioms strong
#print axioms loose
end RetainExit
