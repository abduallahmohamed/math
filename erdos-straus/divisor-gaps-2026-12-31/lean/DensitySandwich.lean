import Density
import DensityProduct
import DensityDefs

namespace Density

private theorem floor_le (Y : ℕ) : (Y.sqrt:ℝ) ≤ Real.sqrt Y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact_mod_cast Nat.sqrt_le Y

private theorem ceil_le (X : ℕ) : Real.sqrt X ≤ (↑(X.sqrt-2:ℕ) : ℝ) + 3 := by
  have h : Real.sqrt X < (X.sqrt.succ : ℝ) := by
    rw [Real.sqrt_lt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.lt_succ_sqrt X
  exact h.le.trans (by exact_mod_cast (show X.sqrt.succ ≤ X.sqrt-2+3 by omega))

private theorem quarter_le (X Y : ℕ) (hy : Y ≤ X.sqrt) :
    (Y.sqrt:ℝ) ≤ (X:ℝ)^((1:ℝ)/4) := by
  have y : (Y:ℝ) ≤ Real.sqrt X := (Nat.cast_le.mpr hy).trans (floor_le X)
  refine ((floor_le Y).trans (Real.sqrt_le_sqrt y)).trans ?_
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Squeeze any count between the short family truncated two places below
the square root and the full cutoff with a fourth-root upper error. -/
theorem sandwich (A : ℝ) (ha : 0<A) :
    ∃ C:ℝ, 0<C ∧ ∀ X N:ℕ, 1≤X → count (Nat.sqrt X - 2) ≤ N →
      (N:ℝ) ≤ count (Nat.sqrt X) + A*(X:ℝ)^((1:ℝ)/4) →
      |(N:ℝ)-main X| ≤ C*(X:ℝ)^((1:ℝ)/4) := by
  let P := ∏' p : Nat.Primes, if (p:ℕ) ∣ 84 then (1:ℝ) else 1 - 1 / (p.val:ℝ)^2
  have hp : 0<P := product_pos
  refine ⟨A+4+P,by positivity,?_⟩
  intro X N hx lo hi
  let q := (X:ℝ)^((1:ℝ)/4)
  have hq : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have hpq : P ≤ P*q := le_mul_of_one_le_right hp.le hq
  have haq : 0 ≤ A*q := mul_nonneg ha.le (le_trans zero_le_one hq)
  have err (Y : ℕ) (hy : Y ≤ X.sqrt) :
      |(count Y:ℝ) - (Y:ℝ)/84*P| ≤ 4*q := by
    have e := estimate Y
    rw [product] at e
    have y : (Y.sqrt:ℝ) ≤ q := quarter_le X Y hy
    exact e.trans (by linarith only [hq,y])
  change |(N:ℝ)-Real.sqrt X / 84 * P| ≤ (A+4+P)*q
  rw [abs_le]
  constructor
  · have e := (abs_le.mp (err (X.sqrt-2) (Nat.sub_le _ _))).1
    have lower : (count (X.sqrt-2):ℝ) ≤ N := Nat.cast_le.mpr lo
    have gap := mul_le_mul_of_nonneg_right (ceil_le X) hp.le
    linarith only [lower,gap,e,hpq,hp,haq]
  · have e := (abs_le.mp (err X.sqrt le_rfl)).2
    have gap := mul_le_mul_of_nonneg_right (floor_le X) hp.le
    change (N:ℝ) ≤ count X.sqrt + A*q at hi
    linarith only [hi,gap,e,hpq,hp]

#print axioms sandwich
end Density
