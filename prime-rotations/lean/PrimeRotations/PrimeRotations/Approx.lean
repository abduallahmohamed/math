import Mathlib
import PrimeRotations.Surj

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedVariables false

/-!
# Rounding error bound

For a real unit quaternion `u` and `K ≥ 2`, round `K • u` coordinatewise to an integer
quaternion `q`.  Then `q ≠ 0` and every entry of the exact rational rotation `rotRat q` differs
from the corresponding entry of the true rotation `rotMat u` by at most `36 / K`
(max-entry norm): `round_rotation_error`.

This is a crude bound; the sharp one (`2 √2 / K` in Frobenius norm, hence also entrywise,
for `K > 1`) is in `ApproxTight.lean`.
-/

open Matrix

namespace PrimeRotations

/-- Product perturbation: `|v₁ v₂ - u₁ u₂| ≤ 2h + h²` when `|uᵢ| ≤ 1` and `|vᵢ - uᵢ| ≤ h`. -/
theorem abs_mul_sub_mul_le {u1 u2 v1 v2 h : ℝ} (hu1 : |u1| ≤ 1) (hu2 : |u2| ≤ 1)
    (h1 : |v1 - u1| ≤ h) (h2 : |v2 - u2| ≤ h) : |v1 * v2 - u1 * u2| ≤ 2 * h + h ^ 2 := by
  have hh : 0 ≤ h := le_trans (abs_nonneg _) h1
  have e : v1 * v2 - u1 * u2 = u1 * (v2 - u2) + (v1 - u1) * u2 + (v1 - u1) * (v2 - u2) := by ring
  have a1 : |u1 * (v2 - u2)| ≤ 1 * h := by
    rw [abs_mul]; exact mul_le_mul hu1 h2 (abs_nonneg _) zero_le_one
  have a2 : |(v1 - u1) * u2| ≤ h * 1 := by
    rw [abs_mul]; exact mul_le_mul h1 hu2 (abs_nonneg _) hh
  have a3 : |(v1 - u1) * (v2 - u2)| ≤ h * h := by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hh
  rw [e]
  calc _ ≤ |u1 * (v2 - u2)| + |(v1 - u1) * u2| + |(v1 - u1) * (v2 - u2)| := abs_add_three _ _ _
    _ ≤ 2 * h + h ^ 2 := by rw [pow_two]; linarith

/-- Entries of a rotation matrix of a unit quaternion are bounded by 1. -/
theorem abs_rotMat_le_one (a b c d : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (i j : Fin 3) :
    |rotMat a b c d i j| ≤ 1 := by
  rw [abs_le]
  fin_cases i <;> fin_cases j <;> constructor <;> simp [rotMat] <;>
    nlinarith [sq_nonneg (b - c), sq_nonneg (b + c), sq_nonneg (a - d), sq_nonneg (a + d),
      sq_nonneg (b - d), sq_nonneg (b + d), sq_nonneg (a - c), sq_nonneg (a + c),
      sq_nonneg (c - d), sq_nonneg (c + d), sq_nonneg (a - b), sq_nonneg (a + b),
      sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- A coordinate of a unit quaternion is at most 1 in absolute value. -/
theorem abs_le_one_of_unit (a b c d : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : |a| ≤ 1 :=
  abs_le.mpr ⟨by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d],
    by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]⟩

/-- The perturbed norm stays `≥ 1/4`. -/
theorem quarter_le_normsq (a b c d a' b' c' d' h : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hh : h ≤ 1 / 4) (ha : |a' - a| ≤ h) (hb : |b' - b| ≤ h) (hc : |c' - c| ≤ h)
    (hd : |d' - d| ≤ h) : 1 / 4 ≤ a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 := by
  have hh0 : 0 ≤ h := le_trans (abs_nonneg _) ha
  have ea : (a' - a) ^ 2 ≤ h ^ 2 := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  have eb : (b' - b) ^ 2 ≤ h ^ 2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  have ec : (c' - c) ^ 2 ≤ h ^ 2 := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
  have ed : (d' - d) ^ 2 ≤ h ^ 2 := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
  have h2 : h ^ 2 ≤ 1 / 16 := by nlinarith
  have s1 := sq_nonneg (2 * a' - a)
  have s2 := sq_nonneg (2 * b' - b)
  have s3 := sq_nonneg (2 * c' - c)
  have s4 := sq_nonneg (2 * d' - d)
  linarith

/-- Entrywise perturbation of the un-normalised matrix, and of the norm. -/
theorem abs_rotMat_sub_le (a b c d a' b' c' d' h : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (ha : |a' - a| ≤ h) (hb : |b' - b| ≤ h) (hc : |c' - c| ≤ h) (hd : |d' - d| ≤ h) :
    |a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 - 1| ≤ 4 * (2 * h + h ^ 2) ∧
    ∀ i j : Fin 3, |rotMat a' b' c' d' i j - rotMat a b c d i j| ≤ 4 * (2 * h + h ^ 2) := by
  have ua : |a| ≤ 1 := abs_le_one_of_unit a b c d hu
  have ub : |b| ≤ 1 := abs_le_one_of_unit b a c d (by linarith)
  have uc : |c| ≤ 1 := abs_le_one_of_unit c a b d (by linarith)
  have ud : |d| ≤ 1 := abs_le_one_of_unit d a b c (by linarith)
  obtain ⟨aa1, aa2⟩ := abs_le.mp (abs_mul_sub_mul_le ua ua ha ha)
  obtain ⟨bb1, bb2⟩ := abs_le.mp (abs_mul_sub_mul_le ub ub hb hb)
  obtain ⟨cc1, cc2⟩ := abs_le.mp (abs_mul_sub_mul_le uc uc hc hc)
  obtain ⟨dd1, dd2⟩ := abs_le.mp (abs_mul_sub_mul_le ud ud hd hd)
  obtain ⟨ab1, ab2⟩ := abs_le.mp (abs_mul_sub_mul_le ua ub ha hb)
  obtain ⟨ac1, ac2⟩ := abs_le.mp (abs_mul_sub_mul_le ua uc ha hc)
  obtain ⟨ad1, ad2⟩ := abs_le.mp (abs_mul_sub_mul_le ua ud ha hd)
  obtain ⟨bc1, bc2⟩ := abs_le.mp (abs_mul_sub_mul_le ub uc hb hc)
  obtain ⟨bd1, bd2⟩ := abs_le.mp (abs_mul_sub_mul_le ub ud hb hd)
  obtain ⟨cd1, cd2⟩ := abs_le.mp (abs_mul_sub_mul_le uc ud hc hd)
  clear ua ub uc ud ha hb hc hd
  refine ⟨?_, fun i j => ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]
    fin_cases i <;> fin_cases j <;> constructor <;> simp [rotMat] <;> linarith

/-- Perturbation of a unit quaternion by at most `h ≤ 1/4` per coordinate: the normalised
rotation matrix moves by at most `32 (2h + h²)` in every entry. -/
theorem rot_perturb (a b c d a' b' c' d' h : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hh : h ≤ 1 / 4) (ha : |a' - a| ≤ h) (hb : |b' - b| ≤ h) (hc : |c' - c| ≤ h)
    (hd : |d' - d| ≤ h) (i j : Fin 3) :
    |rotMat a' b' c' d' i j / (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2) -
      rotMat a b c d i j| ≤ 32 * (2 * h + h ^ 2) := by
  have hh0 : 0 ≤ h := le_trans (abs_nonneg _) ha
  have hB0 : 0 ≤ 2 * h + h ^ 2 := by positivity
  have hNv := quarter_le_normsq a b c d a' b' c' d' h hu hh ha hb hc hd
  obtain ⟨hδN, hδR'⟩ := abs_rotMat_sub_le a b c d a' b' c' d' h hu ha hb hc hd
  have hδR := hδR' i j
  have hr := abs_rotMat_le_one a b c d hu i j
  clear hδR' ha hb hc hd hu
  generalize rotMat a' b' c' d' i j = rv at hδR ⊢
  generalize rotMat a b c d i j = r at hδR hr ⊢
  generalize a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 = Nv at hNv hδN ⊢
  have hNpos : 0 < Nv := by linarith
  have e : rv / Nv - r = (rv - r - (Nv - 1) * r) / Nv := by field_simp; ring
  have hnum : |rv - r - (Nv - 1) * r| ≤ 8 * (2 * h + h ^ 2) := by
    have h1 : |(Nv - 1) * r| ≤ 4 * (2 * h + h ^ 2) * 1 := by
      rw [abs_mul]; exact mul_le_mul hδN hr (abs_nonneg _) (by linarith)
    have h2 := abs_sub (rv - r) ((Nv - 1) * r)
    linarith
  rw [e, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have h3 : 32 * (2 * h + h ^ 2) * (1 / 4) ≤ 32 * (2 * h + h ^ 2) * Nv :=
    mul_le_mul_of_nonneg_left hNv (by linarith)
  linarith

/-- **P2: rounding error bound** (max-entry norm, constant `36`, `K ≥ 2`).
Let `(a, b, c, d)` be a real unit quaternion and `q = round (K • (a, b, c, d))` coordinatewise.
Then `N(q) ≠ 0` and every entry of the exact rational rotation `rotRat q` is within `36 / K`
of the corresponding entry of the true rotation matrix `rotMat a b c d`. -/
theorem round_rotation_error (a b c d K : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hK : 2 ≤ K) :
    qnorm (round (K * a)) (round (K * b)) (round (K * c)) (round (K * d)) ≠ 0 ∧
    ∀ i j : Fin 3,
      |((rotRat (round (K * a)) (round (K * b)) (round (K * c)) (round (K * d)) i j : ℚ) : ℝ) -
        rotMat a b c d i j| ≤ 36 / K := by
  have hK0 : 0 < K := by linarith
  have key : ∀ x : ℝ, |K⁻¹ * (round (K * x) : ℝ) - x| ≤ 1 / (2 * K) := by
    intro x
    have h1 := abs_sub_round (K * x)
    rw [abs_sub_comm] at h1
    have e : K⁻¹ * (round (K * x) : ℝ) - x = ((round (K * x) : ℝ) - K * x) / K := by
      field_simp
    rw [e, abs_div, abs_of_pos hK0]
    calc _ ≤ (1 / 2) / K := by gcongr
      _ = 1 / (2 * K) := by ring
  have hh : 1 / (2 * K) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ka := key a
  have kb := key b
  have kc := key c
  have kd := key d
  clear key
  generalize round (K * a) = A at ka ⊢
  generalize round (K * b) = B at kb ⊢
  generalize round (K * c) = C at kc ⊢
  generalize round (K * d) = D at kd ⊢
  have hN4 := quarter_le_normsq a b c d (K⁻¹ * A) (K⁻¹ * B) (K⁻¹ * C) (K⁻¹ * D) (1 / (2 * K))
    hu hh ka kb kc kd
  have hsum : 0 < (K⁻¹ * (A : ℝ)) ^ 2 + (K⁻¹ * (B : ℝ)) ^ 2 + (K⁻¹ * (C : ℝ)) ^ 2 +
      (K⁻¹ * (D : ℝ)) ^ 2 := by linarith
  have hNreal : ((qnorm A B C D : ℤ) : ℝ) = K ^ 2 * ((K⁻¹ * (A : ℝ)) ^ 2 + (K⁻¹ * (B : ℝ)) ^ 2 +
      (K⁻¹ * (C : ℝ)) ^ 2 + (K⁻¹ * (D : ℝ)) ^ 2) := by
    simp only [qnorm]; push_cast; field_simp
  have hNpos : 0 < ((qnorm A B C D : ℤ) : ℝ) := by
    rw [hNreal]; exact mul_pos (by positivity) hsum
  refine ⟨fun h0 => by rw [h0] at hNpos; simp at hNpos, fun i j => ?_⟩
  have P := rot_perturb a b c d (K⁻¹ * A) (K⁻¹ * B) (K⁻¹ * C) (K⁻¹ * D) (1 / (2 * K))
    hu hh ka kb kc kd i j
  have hrot : rotMat (K⁻¹ * (A : ℝ)) (K⁻¹ * B) (K⁻¹ * C) (K⁻¹ * D) i j =
      K⁻¹ ^ 2 * rotMat (A : ℝ) B C D i j := by
    rw [rotMat_smul]; rfl
  have hcast : ((rotRat A B C D i j : ℚ) : ℝ) =
      rotMat (A : ℝ) B C D i j / ((qnorm A B C D : ℤ) : ℝ) := by
    have := congrFun (congrFun (rotInt_map_cast (R := ℝ) A B C D) i) j
    rw [← this]
    simp [rotRat, div_eq_inv_mul]
  have hE : rotMat (K⁻¹ * (A : ℝ)) (K⁻¹ * B) (K⁻¹ * C) (K⁻¹ * D) i j /
      ((K⁻¹ * (A : ℝ)) ^ 2 + (K⁻¹ * (B : ℝ)) ^ 2 + (K⁻¹ * (C : ℝ)) ^ 2 + (K⁻¹ * (D : ℝ)) ^ 2) =
      ((rotRat A B C D i j : ℚ) : ℝ) := by
    rw [hcast, hrot, hNreal]
    generalize (K⁻¹ * (A : ℝ)) ^ 2 + (K⁻¹ * (B : ℝ)) ^ 2 + (K⁻¹ * (C : ℝ)) ^ 2 +
      (K⁻¹ * (D : ℝ)) ^ 2 = S at hsum ⊢
    field_simp
  rw [hE] at P
  have e1 : 32 * (2 * (1 / (2 * K)) + (1 / (2 * K)) ^ 2) = 32 / K + 8 / K ^ 2 := by
    field_simp; ring
  have e2 : 8 / K ^ 2 ≤ 4 / K := by
    rw [div_le_div_iff₀ (by positivity) hK0]; nlinarith
  have e3 : 32 / K + 4 / K = 36 / K := by ring
  linarith

end PrimeRotations
