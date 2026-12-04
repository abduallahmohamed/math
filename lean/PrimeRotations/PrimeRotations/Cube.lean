import Mathlib

set_option linter.style.header false

/-!
# Part A — the 24 rotations of the cube as signed permutations

A signed permutation is a permutation of the three axes together with one sign per axis.
Its matrix has `M[perm i, i] = sign i` (the convention of `prime_rotations.py`).
-/
open Matrix

namespace PrimeRotations

/-- A signed permutation of the three coordinate axes:
`perm i` is where axis `i` goes and `sign i` is the sign it picks up. -/
@[ext]
structure SignedPerm where
  perm : Equiv.Perm (Fin 3)
  sign : Fin 3 → ℤˣ
deriving Fintype

namespace SignedPerm

instance : DecidableEq SignedPerm := fun g h =>
  decidable_of_iff (g.perm = h.perm ∧ g.sign = h.sign) SignedPerm.ext_iff.symm

/-- The integer matrix of a signed permutation: `M[perm c, c] = sign c`. -/
def toMatrix (g : SignedPerm) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => if g.perm c = r then (g.sign c : ℤ) else 0

@[simp] theorem toMatrix_apply (g : SignedPerm) (r c : Fin 3) :
    g.toMatrix r c = if g.perm c = r then (g.sign c : ℤ) else 0 := rfl

/-- The O(1) action on a vector: `out[perm i] = sign i * v i` (three moves, three sign flips). -/
def apply (g : SignedPerm) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun r => (g.sign (g.perm.symm r) : ℤ) * v (g.perm.symm r)

/-- Composition (`g * h` is "g after h"), exactly as `CubeRot.__mul__` in the Python file. -/
instance : Mul SignedPerm :=
  ⟨fun g h => ⟨g.perm * h.perm, fun i => g.sign (h.perm i) * h.sign i⟩⟩

instance : One SignedPerm := ⟨⟨1, fun _ => 1⟩⟩

instance : Inv SignedPerm :=
  ⟨fun g => ⟨g.perm⁻¹, fun i => (g.sign (g.perm⁻¹ i))⁻¹⟩⟩

@[simp] theorem mul_perm (g h : SignedPerm) : (g * h).perm = g.perm * h.perm := rfl
@[simp] theorem mul_sign (g h : SignedPerm) (i : Fin 3) :
    (g * h).sign i = g.sign (h.perm i) * h.sign i := rfl
@[simp] theorem one_perm : (1 : SignedPerm).perm = 1 := rfl
@[simp] theorem one_sign (i : Fin 3) : (1 : SignedPerm).sign i = 1 := rfl
@[simp] theorem inv_perm (g : SignedPerm) : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] theorem inv_sign (g : SignedPerm) (i : Fin 3) :
    g⁻¹.sign i = (g.sign (g.perm⁻¹ i))⁻¹ := rfl

/-- Signed permutations form a group (the hyperoctahedral group of order 48). -/
instance : Group SignedPerm where
  mul_assoc a b c := by ext <;> simp [mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

/-- `apply` is matrix–vector multiplication. -/
theorem apply_eq_mulVec (g : SignedPerm) (v : Fin 3 → ℤ) :
    g.apply v = g.toMatrix.mulVec v := by
  funext r
  simp only [apply, Matrix.mulVec, dotProduct, toMatrix_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (g.perm.symm r)]
  · simp
  · intro b _ hb
    have : g.perm b ≠ r := by
      intro h; apply hb; rw [← h]; simp
    simp [this]
  · simp

/-- Multiplication of signed permutations is matrix multiplication. -/
@[simp] theorem toMatrix_mul (g h : SignedPerm) :
    (g * h).toMatrix = g.toMatrix * h.toMatrix := by
  ext r c
  simp only [toMatrix_apply, mul_perm, mul_sign, Matrix.mul_apply, Equiv.Perm.coe_mul,
    Function.comp_apply, Units.val_mul, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (h.perm c)]
  · simp only [ite_true]
    rfl
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

@[simp] theorem toMatrix_one : (1 : SignedPerm).toMatrix = 1 := by
  ext r c
  simp [Matrix.one_apply, eq_comm]

/-- The inverse signed permutation has the transposed matrix. -/
@[simp] theorem toMatrix_inv (g : SignedPerm) : g⁻¹.toMatrix = g.toMatrixᵀ := by
  ext r c
  simp only [toMatrix_apply, inv_perm, inv_sign, Matrix.transpose_apply, Int.units_inv_eq_self]
  by_cases h : g.perm r = c
  · subst h; simp
  · have h2 : g.perm.symm c ≠ r := by
      intro h'; apply h; rw [← h']; simp
    simp [h, h2]

/-- Every signed-permutation matrix is orthogonal: `Mᵀ * M = 1`. -/
theorem toMatrix_orthogonal (g : SignedPerm) : g.toMatrixᵀ * g.toMatrix = 1 := by
  rw [← toMatrix_inv, ← toMatrix_mul, inv_mul_cancel, toMatrix_one]

theorem toMatrix_orthogonal' (g : SignedPerm) : g.toMatrix * g.toMatrixᵀ = 1 := by
  rw [← toMatrix_inv, ← toMatrix_mul, mul_inv_cancel, toMatrix_one]

/-- The matrix determines the signed permutation. -/
theorem toMatrix_injective : Function.Injective toMatrix := by
  intro g h hgh
  have key : ∀ c, g.perm c = h.perm c ∧ g.sign c = h.sign c := by
    intro c
    have h1 := congrFun (congrFun hgh (g.perm c)) c
    by_cases hc : h.perm c = g.perm c
    · simp only [toMatrix_apply, hc, ite_true] at h1
      exact ⟨hc.symm, Units.ext h1⟩
    · simp only [toMatrix_apply, hc, ite_true, ite_false] at h1
      exact absurd h1 (Units.ne_zero _)
  ext c
  · rw [(key c).1]
  · rw [(key c).2]

/-- `toMatrix` as a monoid homomorphism into integer matrices. -/
def toMatrixHom : SignedPerm →* Matrix (Fin 3) (Fin 3) ℤ where
  toFun := toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

/-- Determinant formula: `det = sign(perm) * ∏ signs`. -/
theorem det_toMatrix (g : SignedPerm) :
    g.toMatrix.det = (Equiv.Perm.sign g.perm : ℤ) * ∏ i, (g.sign i : ℤ) := by
  have h1 : g.toMatrix.submatrix g.perm id = Matrix.diagonal fun i => (g.sign i : ℤ) := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq, toMatrix_apply, Matrix.diagonal_apply,
      EmbeddingLike.apply_eq_iff_eq]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Ne.symm hrc]
  have h2 := Matrix.det_permute g.perm g.toMatrix
  rw [h1, Matrix.det_diagonal] at h2
  have h3 : ((Equiv.Perm.sign g.perm : ℤˣ) : ℤ) * ((Equiv.Perm.sign g.perm : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  rw [h2, ← mul_assoc]
  simp [h3]

end SignedPerm

open SignedPerm

/-- The rotation group of the cube: signed permutations of determinant `+1`. -/
def cubeGroup : Subgroup SignedPerm where
  carrier := {g | g.toMatrix.det = 1}
  mul_mem' {a b} ha hb := by
    change (a * b).toMatrix.det = 1
    change a.toMatrix.det = 1 at ha
    change b.toMatrix.det = 1 at hb
    rw [toMatrix_mul, Matrix.det_mul, ha, hb, mul_one]
  one_mem' := by
    change (1 : SignedPerm).toMatrix.det = 1
    simp
  inv_mem' {a} ha := by
    change a⁻¹.toMatrix.det = 1
    change a.toMatrix.det = 1 at ha
    rw [toMatrix_inv, Matrix.det_transpose, ha]

theorem mem_cubeGroup_iff (g : SignedPerm) : g ∈ cubeGroup ↔ g.toMatrix.det = 1 := Iff.rfl

instance (g : SignedPerm) : Decidable (g ∈ cubeGroup) :=
  decidable_of_iff ((Equiv.Perm.sign g.perm : ℤ) * ∏ i, (g.sign i : ℤ) = 1)
    (by rw [mem_cubeGroup_iff, det_toMatrix])

/-- Closure under multiplication, stated directly on matrices. -/
theorem cube_mul_closed (g h : SignedPerm) (hg : g.toMatrix.det = 1) (hh : h.toMatrix.det = 1) :
    ∃ k : SignedPerm, k.toMatrix = g.toMatrix * h.toMatrix ∧ k.toMatrix.det = 1 :=
  ⟨g * h, toMatrix_mul g h, cubeGroup.mul_mem hg hh⟩

/-- Closure under inverse, stated directly on matrices. -/
theorem cube_inv_closed (g : SignedPerm) (hg : g.toMatrix.det = 1) :
    ∃ k : SignedPerm, k.toMatrix * g.toMatrix = 1 ∧ g.toMatrix * k.toMatrix = 1 ∧
      k.toMatrix.det = 1 :=
  ⟨g⁻¹, by rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one],
    by rw [← toMatrix_mul, mul_inv_cancel, toMatrix_one], cubeGroup.inv_mem hg⟩

/-- There are 48 signed permutations. -/
theorem card_signedPerm : Fintype.card SignedPerm = 48 := by decide

/-- Exactly 24 signed permutations have determinant `+1`. -/
theorem card_cubeGroup : Fintype.card cubeGroup = 24 := by decide

/-! ### The three quarter turns -/

/-- Quarter turn about X: perm `(0,2,1)`, signs `(1,1,-1)`. -/
def RX : SignedPerm := ⟨Equiv.swap 1 2, ![1, 1, -1]⟩
/-- Quarter turn about Y: perm `(2,1,0)`, signs `(-1,1,1)`. -/
def RY : SignedPerm := ⟨Equiv.swap 0 2, ![-1, 1, 1]⟩
/-- Quarter turn about Z: perm `(1,0,2)`, signs `(1,-1,1)`. -/
def RZ : SignedPerm := ⟨Equiv.swap 0 1, ![1, -1, 1]⟩

/-- `RX` is the standard 90° rotation about the X axis. -/
theorem RX_toMatrix : RX.toMatrix = !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by decide
/-- `RY` is the standard 90° rotation about the Y axis. -/
theorem RY_toMatrix : RY.toMatrix = !![0, 0, 1; 0, 1, 0; -1, 0, 0] := by decide
/-- `RZ` is the standard 90° rotation about the Z axis. -/
theorem RZ_toMatrix : RZ.toMatrix = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by decide

theorem RX_mem : RX ∈ cubeGroup := by decide
theorem RY_mem : RY ∈ cubeGroup := by decide
theorem RZ_mem : RZ ∈ cubeGroup := by decide

/-- The cube group is not commutative. -/
theorem RX_mul_RY_ne : RX * RY ≠ RY * RX := by decide

/-- ... also as a statement about matrices. -/
theorem RX_RY_matrix_ne : RX.toMatrix * RY.toMatrix ≠ RY.toMatrix * RX.toMatrix := by
  rw [← toMatrix_mul, ← toMatrix_mul]
  exact fun h => RX_mul_RY_ne (toMatrix_injective h)

theorem RX_pow_four : RX ^ 4 = 1 := by decide
theorem RY_pow_four : RY ^ 4 = 1 := by decide
theorem RZ_pow_four : RZ ^ 4 = 1 := by decide

/-- Four quarter turns are the identity matrix. -/
theorem RX_toMatrix_pow_four : RX.toMatrix ^ 4 = 1 := by
  have := congrArg toMatrixHom RX_pow_four
  rwa [map_pow, map_one] at this

end PrimeRotations
