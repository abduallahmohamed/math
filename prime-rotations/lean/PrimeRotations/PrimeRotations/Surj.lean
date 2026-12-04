import Mathlib
import PrimeRotations.Unique

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

/-!
# Surjectivity: every rational rotation comes from an integer quaternion

* `exists_int_quat_of_SO3` — every `R ∈ SO(3, ℚ)` equals `rotRat a b c d` for integers
  `a, b, c, d`, not all zero.
* `SO3_eq_prod_prime_rotations` — hence every `R ∈ SO(3, ℚ)` is `(1/N) •` a product of
  prime-norm integer rotations times a unit rotation.
-/

open Quaternion Matrix

namespace PrimeRotations

/-- The un-normalised Euler–Rodrigues matrix over any commutative ring. -/
def rotMat {R : Type*} [CommRing R] (a b c d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c);
     2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b);
     2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d]

/-- `rotMat` is homogeneous of degree 2. -/
theorem rotMat_smul {R : Type*} [CommRing R] (k a b c d : R) :
    rotMat (k * a) (k * b) (k * c) (k * d) = k ^ 2 • rotMat a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat] <;> ring

/-- Casting `rotInt` to a ring is `rotMat` of the casts. -/
theorem rotInt_map_cast {R : Type*} [CommRing R] (a b c d : ℤ) :
    (rotInt a b c d).map (Int.cast : ℤ → R) = rotMat (a : R) b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotInt, rotMat]

/-- Scalar core of surjectivity: from the orthogonality (`c`, `w`) and cofactor (`f`) relations
of a rotation matrix, one of the four Shepperd candidates is a rational quaternion `q` with
`rot q = N(q) • R`.  The certificates were found by linear algebra and are checked by `ring`. -/
theorem exists_rat_quat_scalar (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℚ)
    (c00 : r00^2 + r10^2 + r20^2 - 1 = 0)
    (c01 : r00*r01 + r10*r11 + r20*r21 = 0)
    (c02 : r00*r02 + r10*r12 + r20*r22 = 0)
    (c11 : r01^2 + r11^2 + r21^2 - 1 = 0)
    (c12 : r01*r02 + r11*r12 + r21*r22 = 0)
    (c22 : r02^2 + r12^2 + r22^2 - 1 = 0)
    (w00 : r00^2 + r01^2 + r02^2 - 1 = 0)
    (w01 : r00*r10 + r01*r11 + r02*r12 = 0)
    (w02 : r00*r20 + r01*r21 + r02*r22 = 0)
    (w11 : r10^2 + r11^2 + r12^2 - 1 = 0)
    (w12 : r10*r20 + r11*r21 + r12*r22 = 0)
    (w22 : r20^2 + r21^2 + r22^2 - 1 = 0)
    (f00 : r00 - r11*r22 + r12*r21 = 0)
    (f01 : r01 + r10*r22 - r12*r20 = 0)
    (f02 : r02 - r10*r21 + r11*r20 = 0)
    (f10 : r01*r22 - r02*r21 + r10 = 0)
    (f11 : -r00*r22 + r02*r20 + r11 = 0)
    (f12 : r00*r21 - r01*r20 + r12 = 0)
    (f20 : -r01*r12 + r02*r11 + r20 = 0)
    (f21 : r00*r12 - r02*r10 + r21 = 0)
    (f22 : -r00*r11 + r01*r10 + r22 = 0) :
    ∃ a b c d : ℚ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0 ∧
      rotMat a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • !![r00, r01, r02; r10, r11, r12; r20, r21, r22] := by
  have hcase : (1 + r00 + r11 + r22) ≠ 0 ∨ (1 + r00 - r11 - r22) ≠ 0 ∨ (1 - r00 + r11 - r22) ≠ 0 ∨ (1 - r00 - r11 + r22) ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    linarith
  rcases hcase with ht | ht | ht | ht
  · have hN : (1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2 = 4 * (1 + r00 + r11 + r22) := by
      linear_combination (1) * c00 + (1) * c11 + (1) * c22 + (-2) * f00 + (-2) * f11 + (-2) * f22
    refine ⟨(1 + r00 + r11 + r22), (r21 - r12), (r02 - r20), (r10 - r01), ?_, ?_⟩
    · rw [hN]; exact mul_ne_zero (by norm_num) ht
    · ext i j
      fin_cases i <;> fin_cases j
      · change (1 + r00 + r11 + r22) * (1 + r00 + r11 + r22) + (r21 - r12) * (r21 - r12) - (r02 - r20) * (r02 - r20) - (r10 - r01) * (r10 - r01) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r00
        linear_combination (-1) * c00 + (1) * c11 + (1) * c22 + (-2) * w00 + (-2) * f00 + (2) * f11 + (2) * f22 - r00 * hN
      · change 2 * ((r21 - r12) * (r02 - r20) - (1 + r00 + r11 + r22) * (r10 - r01)) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r01
        linear_combination (-2) * c01 + (-2) * w01 + (-2) * f01 + (-2) * f10 - r01 * hN
      · change 2 * ((r21 - r12) * (r10 - r01) + (1 + r00 + r11 + r22) * (r02 - r20)) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r02
        linear_combination (-2) * c02 + (-2) * w02 + (-2) * f02 + (-2) * f20 - r02 * hN
      · change 2 * ((r21 - r12) * (r02 - r20) + (1 + r00 + r11 + r22) * (r10 - r01)) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r10
        linear_combination (-2) * c01 + (-2) * w01 + (-2) * f01 + (-2) * f10 - r10 * hN
      · change (1 + r00 + r11 + r22) * (1 + r00 + r11 + r22) - (r21 - r12) * (r21 - r12) + (r02 - r20) * (r02 - r20) - (r10 - r01) * (r10 - r01) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r11
        linear_combination (1) * c00 + (-1) * c11 + (1) * c22 + (-2) * w11 + (2) * f00 + (-2) * f11 + (2) * f22 - r11 * hN
      · change 2 * ((r02 - r20) * (r10 - r01) - (1 + r00 + r11 + r22) * (r21 - r12)) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r12
        linear_combination (-2) * c12 + (-2) * w12 + (-2) * f12 + (-2) * f21 - r12 * hN
      · change 2 * ((r21 - r12) * (r10 - r01) - (1 + r00 + r11 + r22) * (r02 - r20)) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r20
        linear_combination (-2) * c02 + (-2) * w02 + (-2) * f02 + (-2) * f20 - r20 * hN
      · change 2 * ((r02 - r20) * (r10 - r01) + (1 + r00 + r11 + r22) * (r21 - r12)) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r21
        linear_combination (-2) * c12 + (-2) * w12 + (-2) * f12 + (-2) * f21 - r21 * hN
      · change (1 + r00 + r11 + r22) * (1 + r00 + r11 + r22) - (r21 - r12) * (r21 - r12) - (r02 - r20) * (r02 - r20) + (r10 - r01) * (r10 - r01) = ((1 + r00 + r11 + r22) ^ 2 + (r21 - r12) ^ 2 + (r02 - r20) ^ 2 + (r10 - r01) ^ 2) * r22
        linear_combination (-1) * c00 + (-1) * c11 + (-3) * c22 + (2) * w00 + (2) * w11 + (2) * f00 + (2) * f11 + (-2) * f22 - r22 * hN
  · have hN : (r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2 = 4 * (1 + r00 - r11 - r22) := by
      linear_combination (1) * c00 + (1) * c11 + (1) * c22 + (-2) * f00 + (2) * f11 + (2) * f22
    refine ⟨(r21 - r12), (1 + r00 - r11 - r22), (r10 + r01), (r02 + r20), ?_, ?_⟩
    · rw [hN]; exact mul_ne_zero (by norm_num) ht
    · ext i j
      fin_cases i <;> fin_cases j
      · change (r21 - r12) * (r21 - r12) + (1 + r00 - r11 - r22) * (1 + r00 - r11 - r22) - (r10 + r01) * (r10 + r01) - (r02 + r20) * (r02 + r20) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r00
        linear_combination (-1) * c00 + (1) * c11 + (1) * c22 + (-2) * w00 + (-2) * f00 + (-2) * f11 + (-2) * f22 - r00 * hN
      · change 2 * ((1 + r00 - r11 - r22) * (r10 + r01) - (r21 - r12) * (r02 + r20)) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r01
        linear_combination (-2) * c01 + (2) * w01 + (-2) * f01 + (2) * f10 - r01 * hN
      · change 2 * ((1 + r00 - r11 - r22) * (r02 + r20) + (r21 - r12) * (r10 + r01)) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r02
        linear_combination (-2) * c02 + (2) * w02 + (-2) * f02 + (2) * f20 - r02 * hN
      · change 2 * ((1 + r00 - r11 - r22) * (r10 + r01) + (r21 - r12) * (r02 + r20)) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r10
        linear_combination (2) * c01 + (-2) * w01 + (2) * f01 + (-2) * f10 - r10 * hN
      · change (r21 - r12) * (r21 - r12) - (1 + r00 - r11 - r22) * (1 + r00 - r11 - r22) + (r10 + r01) * (r10 + r01) - (r02 + r20) * (r02 + r20) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r11
        linear_combination (-1) * c00 + (1) * c11 + (-1) * c22 + (2) * w11 + (-2) * f00 + (-2) * f11 + (2) * f22 - r11 * hN
      · change 2 * ((r10 + r01) * (r02 + r20) - (r21 - r12) * (1 + r00 - r11 - r22)) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r12
        linear_combination (2) * c12 + (2) * w12 + (-2) * f12 + (-2) * f21 - r12 * hN
      · change 2 * ((1 + r00 - r11 - r22) * (r02 + r20) - (r21 - r12) * (r10 + r01)) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r20
        linear_combination (2) * c02 + (-2) * w02 + (2) * f02 + (-2) * f20 - r20 * hN
      · change 2 * ((r10 + r01) * (r02 + r20) + (r21 - r12) * (1 + r00 - r11 - r22)) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r21
        linear_combination (2) * c12 + (2) * w12 + (-2) * f12 + (-2) * f21 - r21 * hN
      · change (r21 - r12) * (r21 - r12) - (1 + r00 - r11 - r22) * (1 + r00 - r11 - r22) - (r10 + r01) * (r10 + r01) + (r02 + r20) * (r02 + r20) = ((r21 - r12) ^ 2 + (1 + r00 - r11 - r22) ^ 2 + (r10 + r01) ^ 2 + (r02 + r20) ^ 2) * r22
        linear_combination (1) * c00 + (1) * c11 + (3) * c22 + (-2) * w00 + (-2) * w11 + (-2) * f00 + (2) * f11 + (-2) * f22 - r22 * hN
  · have hN : (r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2 = 4 * (1 - r00 + r11 - r22) := by
      linear_combination (1) * c00 + (1) * c11 + (1) * c22 + (2) * f00 + (-2) * f11 + (2) * f22
    refine ⟨(r02 - r20), (r10 + r01), (1 - r00 + r11 - r22), (r21 + r12), ?_, ?_⟩
    · rw [hN]; exact mul_ne_zero (by norm_num) ht
    · ext i j
      fin_cases i <;> fin_cases j
      · change (r02 - r20) * (r02 - r20) + (r10 + r01) * (r10 + r01) - (1 - r00 + r11 - r22) * (1 - r00 + r11 - r22) - (r21 + r12) * (r21 + r12) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r00
        linear_combination (1) * c00 + (-1) * c11 + (-1) * c22 + (2) * w00 + (-2) * f00 + (-2) * f11 + (2) * f22 - r00 * hN
      · change 2 * ((r10 + r01) * (1 - r00 + r11 - r22) - (r02 - r20) * (r21 + r12)) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r01
        linear_combination (2) * c01 + (-2) * w01 + (-2) * f01 + (2) * f10 - r01 * hN
      · change 2 * ((r10 + r01) * (r21 + r12) + (r02 - r20) * (1 - r00 + r11 - r22)) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r02
        linear_combination (2) * c02 + (2) * w02 + (-2) * f02 + (-2) * f20 - r02 * hN
      · change 2 * ((r10 + r01) * (1 - r00 + r11 - r22) + (r02 - r20) * (r21 + r12)) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r10
        linear_combination (-2) * c01 + (2) * w01 + (2) * f01 + (-2) * f10 - r10 * hN
      · change (r02 - r20) * (r02 - r20) - (r10 + r01) * (r10 + r01) + (1 - r00 + r11 - r22) * (1 - r00 + r11 - r22) - (r21 + r12) * (r21 + r12) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r11
        linear_combination (1) * c00 + (-1) * c11 + (1) * c22 + (-2) * w11 + (-2) * f00 + (-2) * f11 + (-2) * f22 - r11 * hN
      · change 2 * ((1 - r00 + r11 - r22) * (r21 + r12) - (r02 - r20) * (r10 + r01)) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r12
        linear_combination (-2) * c12 + (2) * w12 + (-2) * f12 + (2) * f21 - r12 * hN
      · change 2 * ((r10 + r01) * (r21 + r12) - (r02 - r20) * (1 - r00 + r11 - r22)) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r20
        linear_combination (2) * c02 + (2) * w02 + (-2) * f02 + (-2) * f20 - r20 * hN
      · change 2 * ((1 - r00 + r11 - r22) * (r21 + r12) + (r02 - r20) * (r10 + r01)) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r21
        linear_combination (2) * c12 + (-2) * w12 + (2) * f12 + (-2) * f21 - r21 * hN
      · change (r02 - r20) * (r02 - r20) - (r10 + r01) * (r10 + r01) - (1 - r00 + r11 - r22) * (1 - r00 + r11 - r22) + (r21 + r12) * (r21 + r12) = ((r02 - r20) ^ 2 + (r10 + r01) ^ 2 + (1 - r00 + r11 - r22) ^ 2 + (r21 + r12) ^ 2) * r22
        linear_combination (1) * c00 + (1) * c11 + (3) * c22 + (-2) * w00 + (-2) * w11 + (2) * f00 + (-2) * f11 + (-2) * f22 - r22 * hN
  · have hN : (r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2 = 4 * (1 - r00 - r11 + r22) := by
      linear_combination (1) * c00 + (1) * c11 + (1) * c22 + (2) * f00 + (2) * f11 + (-2) * f22
    refine ⟨(r10 - r01), (r02 + r20), (r21 + r12), (1 - r00 - r11 + r22), ?_, ?_⟩
    · rw [hN]; exact mul_ne_zero (by norm_num) ht
    · ext i j
      fin_cases i <;> fin_cases j
      · change (r10 - r01) * (r10 - r01) + (r02 + r20) * (r02 + r20) - (r21 + r12) * (r21 + r12) - (1 - r00 - r11 + r22) * (1 - r00 - r11 + r22) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r00
        linear_combination (1) * c00 + (-1) * c11 + (-1) * c22 + (2) * w00 + (-2) * f00 + (2) * f11 + (-2) * f22 - r00 * hN
      · change 2 * ((r02 + r20) * (r21 + r12) - (r10 - r01) * (1 - r00 - r11 + r22)) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r01
        linear_combination (2) * c01 + (2) * w01 + (-2) * f01 + (-2) * f10 - r01 * hN
      · change 2 * ((r02 + r20) * (1 - r00 - r11 + r22) + (r10 - r01) * (r21 + r12)) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r02
        linear_combination (2) * c02 + (-2) * w02 + (-2) * f02 + (2) * f20 - r02 * hN
      · change 2 * ((r02 + r20) * (r21 + r12) + (r10 - r01) * (1 - r00 - r11 + r22)) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r10
        linear_combination (2) * c01 + (2) * w01 + (-2) * f01 + (-2) * f10 - r10 * hN
      · change (r10 - r01) * (r10 - r01) - (r02 + r20) * (r02 + r20) + (r21 + r12) * (r21 + r12) - (1 - r00 - r11 + r22) * (1 - r00 - r11 + r22) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r11
        linear_combination (-1) * c00 + (1) * c11 + (-1) * c22 + (2) * w11 + (2) * f00 + (-2) * f11 + (-2) * f22 - r11 * hN
      · change 2 * ((r21 + r12) * (1 - r00 - r11 + r22) - (r10 - r01) * (r02 + r20)) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r12
        linear_combination (2) * c12 + (-2) * w12 + (-2) * f12 + (2) * f21 - r12 * hN
      · change 2 * ((r02 + r20) * (1 - r00 - r11 + r22) - (r10 - r01) * (r21 + r12)) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r20
        linear_combination (-2) * c02 + (2) * w02 + (2) * f02 + (-2) * f20 - r20 * hN
      · change 2 * ((r21 + r12) * (1 - r00 - r11 + r22) + (r10 - r01) * (r02 + r20)) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r21
        linear_combination (-2) * c12 + (2) * w12 + (2) * f12 + (-2) * f21 - r21 * hN
      · change (r10 - r01) * (r10 - r01) - (r02 + r20) * (r02 + r20) - (r21 + r12) * (r21 + r12) + (1 - r00 - r11 + r22) * (1 - r00 - r11 + r22) = ((r10 - r01) ^ 2 + (r02 + r20) ^ 2 + (r21 + r12) ^ 2 + (1 - r00 - r11 + r22) ^ 2) * r22
        linear_combination (-1) * c00 + (-1) * c11 + (-3) * c22 + (2) * w00 + (2) * w11 + (-2) * f00 + (-2) * f11 + (-2) * f22 - r22 * hN

/-- Every rational rotation is `(1/N) • rot q` for a rational quaternion `q`. -/
theorem exists_rat_quat (R : Matrix (Fin 3) (Fin 3) ℚ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℚ) :
    ∃ a b c d : ℚ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0 ∧
      rotMat a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • R := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR
  obtain ⟨ho, hd⟩ := hR
  have h1 : R * Rᵀ = 1 := by
    have := ho
    rw [Matrix.mem_orthogonalGroup_iff] at this
    exact this
  have h2 : Rᵀ * R = 1 := by
    have := ho
    rw [Matrix.mem_orthogonalGroup_iff'] at this
    exact this
  have hadj : R.adjugate = Rᵀ := by
    calc R.adjugate = (Rᵀ * R) * R.adjugate := by rw [h2, one_mul]
      _ = Rᵀ * (R * R.adjugate) := mul_assoc _ _ _
      _ = Rᵀ := by rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
  have hRe : R = !![R 0 0, R 0 1, R 0 2; R 1 0, R 1 1, R 1 2; R 2 0, R 2 1, R 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have c00 : (R 0 0)^2 + (R 1 0)^2 + (R 2 0)^2 - 1 = 0 := by
    have := congrFun (congrFun h2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have c01 : (R 0 0)*(R 0 1) + (R 1 0)*(R 1 1) + (R 2 0)*(R 2 1) = 0 := by
    have := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have c02 : (R 0 0)*(R 0 2) + (R 1 0)*(R 1 2) + (R 2 0)*(R 2 2) = 0 := by
    have := congrFun (congrFun h2 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have c11 : (R 0 1)^2 + (R 1 1)^2 + (R 2 1)^2 - 1 = 0 := by
    have := congrFun (congrFun h2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have c12 : (R 0 1)*(R 0 2) + (R 1 1)*(R 1 2) + (R 2 1)*(R 2 2) = 0 := by
    have := congrFun (congrFun h2 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have c22 : (R 0 2)^2 + (R 1 2)^2 + (R 2 2)^2 - 1 = 0 := by
    have := congrFun (congrFun h2 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have w00 : (R 0 0)^2 + (R 0 1)^2 + (R 0 2)^2 - 1 = 0 := by
    have := congrFun (congrFun h1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have w01 : (R 0 0)*(R 1 0) + (R 0 1)*(R 1 1) + (R 0 2)*(R 1 2) = 0 := by
    have := congrFun (congrFun h1 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have w02 : (R 0 0)*(R 2 0) + (R 0 1)*(R 2 1) + (R 0 2)*(R 2 2) = 0 := by
    have := congrFun (congrFun h1 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have w11 : (R 1 0)^2 + (R 1 1)^2 + (R 1 2)^2 - 1 = 0 := by
    have := congrFun (congrFun h1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have w12 : (R 1 0)*(R 2 0) + (R 1 1)*(R 2 1) + (R 1 2)*(R 2 2) = 0 := by
    have := congrFun (congrFun h1 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have w22 : (R 2 0)^2 + (R 2 1)^2 + (R 2 2)^2 - 1 = 0 := by
    have := congrFun (congrFun h1 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  have f00 : (R 0 0) - (R 1 1)*(R 2 2) + (R 1 2)*(R 2 1) = 0 := by
    have := congrFun (congrFun hadj 0) 0
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  have f01 : (R 0 1) + (R 1 0)*(R 2 2) - (R 1 2)*(R 2 0) = 0 := by
    have := congrFun (congrFun hadj 1) 0
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  have f02 : (R 0 2) - (R 1 0)*(R 2 1) + (R 1 1)*(R 2 0) = 0 := by
    have := congrFun (congrFun hadj 2) 0
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  have f10 : (R 0 1)*(R 2 2) - (R 0 2)*(R 2 1) + (R 1 0) = 0 := by
    have := congrFun (congrFun hadj 0) 1
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  have f11 : -(R 0 0)*(R 2 2) + (R 0 2)*(R 2 0) + (R 1 1) = 0 := by
    have := congrFun (congrFun hadj 1) 1
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  have f12 : (R 0 0)*(R 2 1) - (R 0 1)*(R 2 0) + (R 1 2) = 0 := by
    have := congrFun (congrFun hadj 2) 1
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  have f20 : -(R 0 1)*(R 1 2) + (R 0 2)*(R 1 1) + (R 2 0) = 0 := by
    have := congrFun (congrFun hadj 0) 2
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  have f21 : (R 0 0)*(R 1 2) - (R 0 2)*(R 1 0) + (R 2 1) = 0 := by
    have := congrFun (congrFun hadj 1) 2
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  have f22 : -(R 0 0)*(R 1 1) + (R 0 1)*(R 1 0) + (R 2 2) = 0 := by
    have := congrFun (congrFun hadj 2) 2
    rw [Matrix.adjugate_fin_three] at this
    simp at this
    first | linear_combination this | linear_combination -this
  rw [hRe]
  exact exists_rat_quat_scalar _ _ _ _ _ _ _ _ _ c00 c01 c02 c11 c12 c22 w00 w01 w02 w11 w12 w22 f00 f01 f02 f10 f11 f12 f20 f21 f22

/-- **P1: surjectivity onto `SO(3, ℚ)`.** Every rational rotation matrix is `rotRat a b c d`
for integers `a, b, c, d` with `N = a² + b² + c² + d² ≠ 0` (i.e. not all zero). -/
theorem exists_int_quat_of_SO3 (R : Matrix (Fin 3) (Fin 3) ℚ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℚ) :
    ∃ a b c d : ℤ, qnorm a b c d ≠ 0 ∧ R = rotRat a b c d := by
  obtain ⟨a, b, c, d, hN, hrot⟩ := exists_rat_quat R hR
  have hD : ((a.den * b.den * c.den * d.den : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero a.den_nz b.den_nz) c.den_nz)
      d.den_nz
  have ha : ((a.num * b.den * c.den * d.den : ℤ) : ℚ) = ((a.den * b.den * c.den * d.den : ℕ) : ℚ) * a := by
    push_cast; rw [← Rat.mul_den_eq_num a]; ring
  have hb : ((b.num * a.den * c.den * d.den : ℤ) : ℚ) = ((a.den * b.den * c.den * d.den : ℕ) : ℚ) * b := by
    push_cast; rw [← Rat.mul_den_eq_num b]; ring
  have hc : ((c.num * a.den * b.den * d.den : ℤ) : ℚ) = ((a.den * b.den * c.den * d.den : ℕ) : ℚ) * c := by
    push_cast; rw [← Rat.mul_den_eq_num c]; ring
  have hd : ((d.num * a.den * b.den * c.den : ℤ) : ℚ) = ((a.den * b.den * c.den * d.den : ℕ) : ℚ) * d := by
    push_cast; rw [← Rat.mul_den_eq_num d]; ring
  generalize ((a.den * b.den * c.den * d.den : ℕ) : ℚ) = D at hD ha hb hc hd
  generalize a.num * b.den * c.den * d.den = A at ha
  generalize b.num * a.den * c.den * d.den = B at hb
  generalize c.num * a.den * b.den * d.den = C at hc
  generalize d.num * a.den * b.den * c.den = E at hd
  have hq : ((qnorm A B C E : ℤ) : ℚ) = D ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    simp only [qnorm]; push_cast; rw [ha, hb, hc, hd]; ring
  have hq0 : ((qnorm A B C E : ℤ) : ℚ) ≠ 0 := by
    rw [hq]; exact mul_ne_zero (pow_ne_zero 2 hD) hN
  refine ⟨A, B, C, E, by exact_mod_cast hq0, ?_⟩
  have hs : (D ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))⁻¹ * D ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = 1 := by
    field_simp
  rw [rotRat, rotInt_map_cast, ha, hb, hc, hd, rotMat_smul, hrot, smul_smul, smul_smul, hq, hs,
    one_smul]

/-! ### Corollary: every rational rotation is a product of prime rotations -/

/-- `rotRat` does not change when the quaternion is scaled by a non-zero integer. -/
theorem rotRat_smul (g a b c d : ℤ) (hg : g ≠ 0) :
    rotRat (g * a) (g * b) (g * c) (g * d) = rotRat a b c d := by
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  by_cases hN : qnorm a b c d = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := (qnorm_eq_zero_iff a b c d).mp hN
    simp
  have hN' : ((qnorm a b c d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hN
  have hq : ((qnorm (g * a) (g * b) (g * c) (g * d) : ℤ) : ℚ) =
      (g : ℚ) ^ 2 * ((qnorm a b c d : ℤ) : ℚ) := by
    simp only [qnorm]; push_cast; ring
  rw [rotRat, rotRat, rotInt_map_cast, rotInt_map_cast, hq]
  push_cast
  rw [rotMat_smul, smul_smul]
  congr 1
  field_simp

/-- Every non-zero integer quaternion is an integer multiple of a primitive one. -/
theorem exists_primitive_factor : ∀ n : ℕ, ∀ q : ℍ[ℤ], (normSq q).toNat = n → q ≠ 0 →
    ∃ (g : ℤ) (q0 : ℍ[ℤ]), g ≠ 0 ∧ Primitive q0 ∧ q.re = g * q0.re ∧ q.imI = g * q0.imI ∧
      q.imJ = g * q0.imJ ∧ q.imK = g * q0.imK := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q hn hq
  by_cases hp : Primitive q
  · exact ⟨1, q, one_ne_zero, hp, by simp, by simp, by simp, by simp⟩
  unfold Primitive at hp
  push Not at hp
  obtain ⟨p, hpp, ⟨r0, h0⟩, ⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩⟩ := hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
  have hq' : (⟨r0, r1, r2, r3⟩ : ℍ[ℤ]) ≠ 0 := by
    intro h
    apply hq
    have e0 : r0 = 0 := congrArg (fun z => z.re) h
    have e1 : r1 = 0 := congrArg (fun z => z.imI) h
    have e2 : r2 = 0 := congrArg (fun z => z.imJ) h
    have e3 : r3 = 0 := congrArg (fun z => z.imK) h
    apply Quaternion.ext
    · rw [h0, e0]; simp
    · rw [h1, e1]; simp
    · rw [h2, e2]; simp
    · rw [h3, e3]; simp
  have hnorm : normSq q = (p : ℤ) ^ 2 * normSq (⟨r0, r1, r2, r3⟩ : ℍ[ℤ]) := by
    rw [Quaternion.normSq_def', Quaternion.normSq_def', h0, h1, h2, h3]; ring
  have hpos : 0 < normSq (⟨r0, r1, r2, r3⟩ : ℍ[ℤ]) :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (fun h => hq' (Quaternion.normSq_eq_zero.mp h.symm))
  have hlt : (normSq (⟨r0, r1, r2, r3⟩ : ℍ[ℤ])).toNat < n := by
    have : ((normSq (⟨r0, r1, r2, r3⟩ : ℍ[ℤ])).toNat : ℤ) < n := by
      rw [← hn, Int.toNat_of_nonneg hpos.le, Int.toNat_of_nonneg Quaternion.normSq_nonneg, hnorm]
      have h4 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast this
  obtain ⟨g, q0, hg, hprim, k0, k1, k2, k3⟩ := ih _ hlt _ rfl hq'
  refine ⟨p * g, q0, mul_ne_zero hp0 hg, hprim, ?_, ?_, ?_, ?_⟩
  · rw [h0, mul_assoc]; exact congrArg _ k0
  · rw [h1, mul_assoc]; exact congrArg _ k1
  · rw [h2, mul_assoc]; exact congrArg _ k2
  · rw [h3, mul_assoc]; exact congrArg _ k3

/-- **Every rational rotation is a product of prime rotations.** For `R ∈ SO(3, ℚ)` there are
integer quaternions `π₁, …, π_k` of prime norm and a unit `u` with
`R = (1 / ∏ N(πᵢ)) • (rotQ π₁ * ⋯ * rotQ π_k * rotQ u)`. -/
theorem SO3_eq_prod_prime_rotations (R : Matrix (Fin 3) (Fin 3) ℚ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℚ) :
    ∃ (l : List ℍ[ℤ]) (u : ℍ[ℤ]), (∀ π ∈ l, ∃ p : ℕ, p.Prime ∧ normSq π = (p : ℤ)) ∧
      normSq u = 1 ∧
      R = (((l.map normSq).prod : ℤ) : ℚ)⁻¹ •
        ((l.map rotQ).prod * rotQ u).map (Int.cast : ℤ → ℚ) := by
  obtain ⟨a, b, c, d, hN, hRq⟩ := exists_int_quat_of_SO3 R hR
  have hq : (⟨a, b, c, d⟩ : ℍ[ℤ]) ≠ 0 := by
    intro h
    apply hN
    have e0 : a = 0 := congrArg (fun z => z.re) h
    have e1 : b = 0 := congrArg (fun z => z.imI) h
    have e2 : c = 0 := congrArg (fun z => z.imJ) h
    have e3 : d = 0 := congrArg (fun z => z.imK) h
    rw [e0, e1, e2, e3]; rfl
  obtain ⟨g, q0, hg, hprim, k0, k1, k2, k3⟩ := exists_primitive_factor _ _ rfl hq
  obtain ⟨l, u, hl, hu, hprod, hrot⟩ := exists_rotation_factorization q0 hprim
  refine ⟨l, u, hl, hu, ?_⟩
  have e0 : a = g * q0.re := k0
  have e1 : b = g * q0.imI := k1
  have e2 : c = g * q0.imJ := k2
  have e3 : d = g * q0.imK := k3
  rw [hRq, e0, e1, e2, e3, rotRat_smul _ _ _ _ _ hg, hprod, ← hrot, normSq_eq_qnorm]
  rfl

end PrimeRotations
