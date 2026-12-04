import Mathlib
import PrimeRotations.Cube

set_option linter.style.header false

/-!
# Part B — exact rotations from integer quaternions

`q = a + b i + c j + d k` with integer entries gives the un-normalised Euler–Rodrigues
integer matrix `rotInt a b c d`.  The actual rotation is `(1/N) • rotInt`, with
`N = a² + b² + c² + d²` (`qnorm`).  Primes enter through `N`.
-/

open Matrix Quaternion

namespace PrimeRotations

/-- The un-normalised Euler–Rodrigues matrix of `a + b i + c j + d k`
(the matrix `M` in `qrot` of `prime_rotations.py`, before dividing by `N`). -/
def rotInt (a b c d : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c);
     2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b);
     2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d]

/-- The quaternion norm `N = a² + b² + c² + d²`. -/
def qnorm (a b c d : ℤ) : ℤ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

/-- `rotIntᵀ * rotInt = N² • 1`. -/
theorem rotInt_transpose_mul (a b c d : ℤ) :
    (rotInt a b c d)ᵀ * rotInt a b c d = (qnorm a b c d) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotInt, qnorm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `rotInt * rotIntᵀ = N² • 1`. -/
theorem rotInt_mul_transpose (a b c d : ℤ) :
    rotInt a b c d * (rotInt a b c d)ᵀ = (qnorm a b c d) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotInt, qnorm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `det rotInt = N³`. -/
theorem det_rotInt (a b c d : ℤ) : (rotInt a b c d).det = (qnorm a b c d) ^ 3 := by
  simp [rotInt, qnorm, Matrix.det_fin_three]
  ring

/-! ### The homomorphism property -/

/-- Explicit Hamilton product on 4-tuples (`qmul` in the Python file). -/
def qmul (p q : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

/-- `rotInt` and `qnorm` on 4-tuples. -/
def rotT (q : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 3) (Fin 3) ℤ := rotInt q.1 q.2.1 q.2.2.1 q.2.2.2
/-- The norm on 4-tuples. -/
def normT (q : ℤ × ℤ × ℤ × ℤ) : ℤ := qnorm q.1 q.2.1 q.2.2.1 q.2.2.2

/-- Homomorphism, explicit-product form: `rot (p * q) = rot p * rot q`. -/
theorem rotT_qmul (p q : ℤ × ℤ × ℤ × ℤ) : rotT (qmul p q) = rotT p * rotT q := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨e, f, g, h⟩ := q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotT, qmul, rotInt, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The norm is multiplicative, explicit-product form (Euler's four-square identity). -/
theorem normT_qmul (p q : ℤ × ℤ × ℤ × ℤ) : normT (qmul p q) = normT p * normT q := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨e, f, g, h⟩ := q
  simp only [normT, qmul, qnorm]
  ring

/-- `rotInt` of a Mathlib integer quaternion. -/
def rotQ (q : ℍ[ℤ]) : Matrix (Fin 3) (Fin 3) ℤ := rotInt q.re q.imI q.imJ q.imK

/-- Mathlib's `Quaternion.normSq` is our `qnorm`. -/
theorem normSq_eq_qnorm (q : ℍ[ℤ]) : Quaternion.normSq q = qnorm q.re q.imI q.imJ q.imK := by
  rw [Quaternion.normSq_def']; rfl

/-- Homomorphism for Mathlib quaternions `ℍ[ℤ]`: `rotQ (p * q) = rotQ p * rotQ q`. -/
theorem rotQ_mul (p q : ℍ[ℤ]) : rotQ (p * q) = rotQ p * rotQ q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotQ, rotInt, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The identity quaternion gives the identity matrix. -/
theorem rotQ_one : rotQ 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotQ, rotInt]

/-- `rotQ` as a monoid homomorphism `ℍ[ℤ] →* Matrix (Fin 3) (Fin 3) ℤ`. -/
def rotQHom : ℍ[ℤ] →* Matrix (Fin 3) (Fin 3) ℤ where
  toFun := rotQ
  map_one' := rotQ_one
  map_mul' := rotQ_mul

/-- The norm is multiplicative: `N (p * q) = N p * N q`. -/
theorem normSq_mul (p q : ℍ[ℤ]) :
    Quaternion.normSq (p * q) = Quaternion.normSq p * Quaternion.normSq q :=
  map_mul _ p q

/-- The same in terms of `qnorm`. -/
theorem qnorm_mul (p q : ℍ[ℤ]) :
    qnorm (p * q).re (p * q).imI (p * q).imJ (p * q).imK =
      qnorm p.re p.imI p.imJ p.imK * qnorm q.re q.imI q.imJ q.imK := by
  simp only [← normSq_eq_qnorm, normSq_mul]

/-- Orthogonality and determinant for `ℍ[ℤ]`. -/
theorem rotQ_transpose_mul (q : ℍ[ℤ]) :
    (rotQ q)ᵀ * rotQ q = (Quaternion.normSq q) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  rw [normSq_eq_qnorm]; exact rotInt_transpose_mul _ _ _ _

theorem det_rotQ (q : ℍ[ℤ]) : (rotQ q).det = (Quaternion.normSq q) ^ 3 := by
  rw [normSq_eq_qnorm]; exact det_rotInt _ _ _ _

/-! ### The rational rotation `(1/N) • rotInt` lies in `SO(3, ℚ)` -/

/-- The exact rational rotation matrix `(1/N) • rotInt a b c d`. -/
def rotRat (a b c d : ℤ) : Matrix (Fin 3) (Fin 3) ℚ :=
  ((qnorm a b c d : ℤ) : ℚ)⁻¹ • (rotInt a b c d).map (Int.cast : ℤ → ℚ)

theorem rotRat_transpose_mul (a b c d : ℤ) (hN : qnorm a b c d ≠ 0) :
    (rotRat a b c d)ᵀ * rotRat a b c d = 1 := by
  have h : ((qnorm a b c d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hN
  have key : ((rotInt a b c d).map (Int.cast : ℤ → ℚ))ᵀ * (rotInt a b c d).map (Int.cast : ℤ → ℚ)
      = ((qnorm a b c d : ℤ) : ℚ) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun (rotInt_transpose_mul a b c d) i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this
    exact this
  rw [rotRat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, key, smul_smul, smul_smul]
  have : ((qnorm a b c d : ℤ) : ℚ)⁻¹ * ((qnorm a b c d : ℤ) : ℚ)⁻¹ * ((qnorm a b c d : ℤ) : ℚ) ^ 2
      = 1 := by field_simp
  rw [this, one_smul]

theorem det_rotRat (a b c d : ℤ) (hN : qnorm a b c d ≠ 0) : (rotRat a b c d).det = 1 := by
  have h : ((qnorm a b c d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hN
  have key : ((rotInt a b c d).map (Int.cast : ℤ → ℚ)).det = ((qnorm a b c d : ℤ) : ℚ) ^ 3 := by
    have := congrArg (Int.castRingHom ℚ) (det_rotInt a b c d)
    rw [RingHom.map_det] at this
    simpa using this
  rw [rotRat, Matrix.det_smul, key]
  simp only [Fintype.card_fin]
  field_simp

/-- **Main theorem.** For `N ≠ 0`, `(1/N) • rotInt a b c d ∈ SO(3, ℚ)`. -/
theorem rotRat_mem_specialOrthogonalGroup (a b c d : ℤ) (hN : qnorm a b c d ≠ 0) :
    rotRat a b c d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℚ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, det_rotRat a b c d hN⟩
  rw [Matrix.mem_orthogonalGroup_iff']
  exact rotRat_transpose_mul a b c d hN

/-- `N = 0` only for the zero quaternion, so the hypothesis is just `q ≠ 0`. -/
theorem qnorm_eq_zero_iff (a b c d : ℤ) : qnorm a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    unfold qnorm at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-! ### Concrete prime rotations -/

/-- `1 + k` (norm 2) is twice the 90° Z turn. -/
theorem rotInt_one_add_k : rotInt 1 0 0 1 = 2 • !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by decide
theorem qnorm_one_add_k : qnorm 1 0 0 1 = 2 := by decide

/-- `2 + k` (norm 5) is the 3-4-5 rotation: `rotInt = 5 • (1/5)[[3,-4,0],[4,3,0],[0,0,5]]`. -/
theorem rotInt_two_add_k : rotInt 2 0 0 1 = !![3, -4, 0; 4, 3, 0; 0, 0, 5] := by decide
theorem qnorm_two_add_k : qnorm 2 0 0 1 = 5 := by decide

/-- `3 + 2k` (norm 13) is the 5-12-13 rotation. -/
theorem rotInt_three_add_two_k : rotInt 3 0 0 2 = !![5, -12, 0; 12, 5, 0; 0, 0, 13] := by decide
theorem qnorm_three_add_two_k : qnorm 3 0 0 2 = 13 := by decide

/-- The 3-4-5 rotation sends `(5,0,0)` to `5 • (3,4,0)`, i.e. the rational rotation sends it to
`(3,4,0)`. -/
theorem rotInt_two_add_k_mulVec : (rotInt 2 0 0 1).mulVec ![5, 0, 0] = 5 • ![3, 4, 0] := by decide

/-! ### Link with the cube group: quarter turns are `(1/2) • rotInt (1 + unit)` -/

theorem rotInt_one_add_i : rotInt 1 1 0 0 = 2 • RX.toMatrix := by decide
theorem rotInt_one_add_j : rotInt 1 0 1 0 = 2 • RY.toMatrix := by decide
theorem rotInt_one_add_k' : rotInt 1 0 0 1 = 2 • RZ.toMatrix := by decide

private theorem rotRat_of_eq_two_smul {a b c d : ℤ} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hN : qnorm a b c d = 2) (hM : rotInt a b c d = 2 • M) :
    rotRat a b c d = M.map (Int.cast : ℤ → ℚ) := by
  ext i j
  have := congrFun (congrFun hM i) j
  simp only [Matrix.smul_apply] at this
  simp [rotRat, hN, this]

/-- `RX = (1/2) • rotInt (1 + i)` as rational matrices. -/
theorem RX_eq_rotRat : RX.toMatrix.map (Int.cast : ℤ → ℚ) = rotRat 1 1 0 0 :=
  (rotRat_of_eq_two_smul (by decide) rotInt_one_add_i).symm
/-- `RY = (1/2) • rotInt (1 + j)` as rational matrices. -/
theorem RY_eq_rotRat : RY.toMatrix.map (Int.cast : ℤ → ℚ) = rotRat 1 0 1 0 :=
  (rotRat_of_eq_two_smul (by decide) rotInt_one_add_j).symm
/-- `RZ = (1/2) • rotInt (1 + k)` as rational matrices. -/
theorem RZ_eq_rotRat : RZ.toMatrix.map (Int.cast : ℤ → ℚ) = rotRat 1 0 0 1 :=
  (rotRat_of_eq_two_smul (by decide) rotInt_one_add_k').symm

end PrimeRotations
