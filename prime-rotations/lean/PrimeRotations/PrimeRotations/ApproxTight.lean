import Mathlib
import PrimeRotations.Approx

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedVariables false

/-!
# A tight rounding error bound in the Frobenius norm

For a real unit quaternion `u = (a, b, c, d)` and `K > 1`, let `q = round (K • u)` coordinatewise.
Then, with `‖A‖_F² = frobSq A = ∑ i j, (A i j)²`:

* `round_rotation_frobSq`   : `‖rotRat q - rotMat u‖_F² ≤ 8 / K²`;
* `round_rotation_frobenius`: `‖rotRat q - rotMat u‖_F ≤ 2 √2 / K`;
* `round_rotation_arcsin`   : `‖rotRat q - rotMat u‖_F ≤ 2 √2 · arcsin (1 / K)` (weaker corollary);
* `round_rotation_entry`    : every entry differs by at most `2 √2 / K`.

The key is the exact identity `frob_identity`:
`∑ (N(u) M(x) - N(x) M(u))² = 8 N(x) N(u) (N(x) N(u) - (x · u)²)`,
i.e. `‖R(x) - R(u)‖_F = 2 √2 · sin φ` where `φ` is the angle between `x` and `u` in `ℝ⁴`,
together with `sin φ ≤ 1 / K` because `‖q - K u‖ ≤ 1`.
-/

open Matrix

namespace PrimeRotations

/-- Squared Frobenius norm of a real `3 × 3` matrix. -/
def frobSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

theorem frobSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem sq_entry_le_frobSq (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A i j) ^ 2 ≤ frobSq A := by
  have h1 : (A i j) ^ 2 ≤ ∑ j, (A i j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (A i j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, (A i j) ^ 2 ≤ frobSq A :=
    Finset.single_le_sum (f := fun i => ∑ j, (A i j) ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

/-- **Exact identity.** `∑ᵢⱼ (N(u) M(x) - N(x) M(u))ᵢⱼ² = 8 N(x) N(u) (N(x) N(u) - (x · u)²)`. -/
theorem frob_identity (x0 x1 x2 x3 a b c d : ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * rotMat x0 x1 x2 x3 i j -
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * rotMat a b c d i j) ^ 2 =
    8 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
      ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) -
        (x0 * a + x1 * b + x2 * c + x3 * d) ^ 2) := by
  simp [Fin.sum_univ_three, rotMat]
  ring

private theorem frob_arith (N s K : ℝ) (hN : 0 < N) (hK : 0 < K)
    (hdist : N - 2 * K * s + K ^ 2 ≤ 1) :
    8 * N * 1 * (N * 1 - s ^ 2) / N ^ 2 ≤ 8 / K ^ 2 := by
  have key : K ^ 2 * (N - s ^ 2) ≤ N := by
    nlinarith [sq_nonneg (N - K * s), mul_nonneg hN.le (sub_nonneg.mpr hdist)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * N)]

/-- **Tight bound, squared Frobenius norm.** For a real unit quaternion `(a, b, c, d)` and
`K > 1`, with `q = round (K • (a, b, c, d))`: `N(q) ≠ 0` and
`‖rotRat q - rotMat a b c d‖_F² ≤ 8 / K²`. -/
theorem round_rotation_frobSq (a b c d K : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hK : 1 < K) :
    qnorm (round (K * a)) (round (K * b)) (round (K * c)) (round (K * d)) ≠ 0 ∧
    frobSq ((rotRat (round (K * a)) (round (K * b)) (round (K * c)) (round (K * d))).map
      (Rat.cast : ℚ → ℝ) - rotMat a b c d) ≤ 8 / K ^ 2 := by
  have hK0 : 0 < K := by linarith
  have hr : ∀ t : ℝ, ((round (K * t) : ℝ) - K * t) ^ 2 ≤ 1 / 4 := by
    intro t
    have h2 := abs_le.mp (abs_sub_round (K * t))
    nlinarith [h2.1, h2.2]
  have ha := hr a
  have hb := hr b
  have hc := hr c
  have hd := hr d
  clear hr
  generalize round (K * a) = A at ha ⊢
  generalize round (K * b) = B at hb ⊢
  generalize round (K * c) = C at hc ⊢
  generalize round (K * d) = D at hd ⊢
  have hK2 : K ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = K ^ 2 := by rw [hu, mul_one]
  have hdist : ((A : ℝ) ^ 2 + (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + (D : ℝ) ^ 2) -
      2 * K * ((A : ℝ) * a + (B : ℝ) * b + (C : ℝ) * c + (D : ℝ) * d) + K ^ 2 ≤ 1 := by
    linarith
  have hNpos : 0 < (A : ℝ) ^ 2 + (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + (D : ℝ) ^ 2 := by
    by_contra hN
    push Not at hN
    have e0 : (A : ℝ) ^ 2 = 0 := by
      linarith [sq_nonneg (A : ℝ), sq_nonneg (B : ℝ), sq_nonneg (C : ℝ), sq_nonneg (D : ℝ)]
    have e1 : (B : ℝ) ^ 2 = 0 := by
      linarith [sq_nonneg (A : ℝ), sq_nonneg (B : ℝ), sq_nonneg (C : ℝ), sq_nonneg (D : ℝ)]
    have e2 : (C : ℝ) ^ 2 = 0 := by
      linarith [sq_nonneg (A : ℝ), sq_nonneg (B : ℝ), sq_nonneg (C : ℝ), sq_nonneg (D : ℝ)]
    have e3 : (D : ℝ) ^ 2 = 0 := by
      linarith [sq_nonneg (A : ℝ), sq_nonneg (B : ℝ), sq_nonneg (C : ℝ), sq_nonneg (D : ℝ)]
    have f0 : (A : ℝ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e0
    have f1 : (B : ℝ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e1
    have f2 : (C : ℝ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e2
    have f3 : (D : ℝ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e3
    rw [f0, f1, f2, f3] at hdist
    nlinarith
  have hNreal : ((qnorm A B C D : ℤ) : ℝ) = (A : ℝ) ^ 2 + (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + (D : ℝ) ^ 2 := by
    simp only [qnorm]; push_cast; ring
  refine ⟨fun h0 => by rw [h0] at hNreal; simp at hNreal; linarith, ?_⟩
  have hcast : ∀ i j, ((rotRat A B C D i j : ℚ) : ℝ) = rotMat (A : ℝ) B C D i j /
      ((A : ℝ) ^ 2 + (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + (D : ℝ) ^ 2) := by
    intro i j
    have := congrFun (congrFun (rotInt_map_cast (R := ℝ) A B C D) i) j
    rw [← this, ← hNreal]
    simp [rotRat, div_eq_inv_mul]
  have hF : frobSq ((rotRat A B C D).map (Rat.cast : ℚ → ℝ) - rotMat a b c d) =
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * rotMat (A : ℝ) B C D i j -
          ((A : ℝ) ^ 2 + (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + (D : ℝ) ^ 2) * rotMat a b c d i j) ^ 2) /
        ((A : ℝ) ^ 2 + (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + (D : ℝ) ^ 2) ^ 2 := by
    unfold frobSq
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.sub_apply, Matrix.map_apply]
    rw [hcast i j, hu, one_mul]
    field_simp
  rw [hF, frob_identity, hu]
  exact frob_arith _ _ K hNpos hK0 hdist

/-- **Tight bound, Frobenius norm:** `‖rotRat q - rotMat u‖_F ≤ 2 √2 / K` for `K > 1`. -/
theorem round_rotation_frobenius (a b c d K : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hK : 1 < K) :
    Real.sqrt (frobSq ((rotRat (round (K * a)) (round (K * b)) (round (K * c))
      (round (K * d))).map (Rat.cast : ℚ → ℝ) - rotMat a b c d)) ≤ 2 * Real.sqrt 2 / K := by
  have hK0 : 0 < K := by linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : (2 * Real.sqrt 2 / K) ^ 2 = 8 / K ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [e]
  exact (round_rotation_frobSq a b c d K hu hK).2

/-- **The `arcsin` form:** `‖rotRat q - rotMat u‖_F ≤ 2 √2 · arcsin (1 / K)` for `K > 1`
(a consequence of the sharper `2 √2 / K`). -/
theorem round_rotation_arcsin (a b c d K : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hK : 1 < K) :
    Real.sqrt (frobSq ((rotRat (round (K * a)) (round (K * b)) (round (K * c))
      (round (K * d))).map (Rat.cast : ℚ → ℝ) - rotMat a b c d)) ≤
      2 * Real.sqrt 2 * Real.arcsin (1 / K) := by
  have hK0 : 0 < K := by linarith
  have h1 : 0 ≤ 1 / K := by positivity
  have h2 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK.le
  have h3 : 1 / K ≤ Real.arcsin (1 / K) := by
    have := Real.sin_le (Real.arcsin_nonneg.mpr h1)
    rwa [Real.sin_arcsin (by linarith) h2] at this
  calc _ ≤ 2 * Real.sqrt 2 / K := round_rotation_frobenius a b c d K hu hK
    _ = 2 * Real.sqrt 2 * (1 / K) := by ring
    _ ≤ 2 * Real.sqrt 2 * Real.arcsin (1 / K) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Entrywise corollary:** every entry of `rotRat q` is within `2 √2 / K` (`< 2.83 / K`) of
the corresponding entry of the true rotation, for `K > 1`. -/
theorem round_rotation_entry (a b c d K : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hK : 1 < K) (i j : Fin 3) :
    |((rotRat (round (K * a)) (round (K * b)) (round (K * c)) (round (K * d)) i j : ℚ) : ℝ) -
      rotMat a b c d i j| ≤ 2 * Real.sqrt 2 / K := by
  have h := sq_entry_le_frobSq ((rotRat (round (K * a)) (round (K * b)) (round (K * c))
      (round (K * d))).map (Rat.cast : ℚ → ℝ) - rotMat a b c d) i j
  exact (Real.abs_le_sqrt h).trans (round_rotation_frobenius a b c d K hu hK)

/-- `2 √2 < 3`, so the entrywise error is below `3 / K`. -/
theorem round_rotation_entry_three (a b c d K : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hK : 1 < K) (i j : Fin 3) :
    |((rotRat (round (K * a)) (round (K * b)) (round (K * c)) (round (K * d)) i j : ℚ) : ℝ) -
      rotMat a b c d i j| ≤ 3 / K := by
  have hK0 : 0 < K := by linarith
  have h := round_rotation_entry a b c d K hu hK i j
  have hs : 2 * Real.sqrt 2 ≤ 3 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  exact h.trans (div_le_div_of_nonneg_right hs hK0.le)

open scoped Matrix.Norms.Frobenius in
/-- `frobSq` is the square of Mathlib's Frobenius norm. -/
theorem frobenius_norm_eq_sqrt_frobSq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A‖ = Real.sqrt (frobSq A) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp [frobSq]

open scoped Matrix.Norms.Frobenius in
/-- The tight bound stated with Mathlib's Frobenius norm. -/
theorem round_rotation_frobenius_norm (a b c d K : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hK : 1 < K) :
    ‖(rotRat (round (K * a)) (round (K * b)) (round (K * c)) (round (K * d))).map
      (Rat.cast : ℚ → ℝ) - rotMat a b c d‖ ≤ 2 * Real.sqrt 2 / K := by
  rw [frobenius_norm_eq_sqrt_frobSq]
  exact round_rotation_frobenius a b c d K hu hK

end PrimeRotations
