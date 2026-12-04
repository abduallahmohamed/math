import Mathlib
import PrimeRotations.Cube

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedVariables false
set_option linter.style.show false
set_option linter.style.numericProjections false

/-!
# The 24 signed permutations are the rotation group of the cube

* `int_SO3_iff_cubeGroup` (G1) — an integer matrix is orthogonal with determinant 1 iff it is
  the matrix of an element of `cubeGroup`: `SO(3, ℤ) = cubeGroup`.
* `preserves_vertices_iff` (G2) — a real rotation `R ∈ SO(3, ℝ)` maps the 8 vertices
  `(±1, ±1, ±1)` of the cube into themselves iff it is (the cast of) an element of `cubeGroup`.
* `cubeSymmetryGroup`, `cubeEquiv`, `natCard_cubeSymmetryGroup` (G3) — the rotations preserving
  the vertex set form a subgroup of `SO(3, ℝ)`, isomorphic to `cubeGroup`, of order 24.
-/

open Matrix

namespace PrimeRotations

open SignedPerm

/-! ### G1: `SO(3, ℤ)` is the cube group -/

theorem three_sq_eq_one (x y z : ℤ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (|x| = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ |y| = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ |z| = 1) := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg z]
  have hz : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z <;> revert h <;> decide

/-- An integer matrix with orthonormal columns is a signed permutation matrix. -/
theorem exists_signedPerm_of_orthogonal (M : Matrix (Fin 3) (Fin 3) ℤ) (h : Mᵀ * M = 1) :
    ∃ g : SignedPerm, g.toMatrix = M := by
  have hcol : ∀ c, ∃ r, |M r c| = 1 ∧ ∀ r', r' ≠ r → M r' c = 0 := by
    intro c
    have hc : M 0 c ^ 2 + M 1 c ^ 2 + M 2 c ^ 2 = 1 := by
      have := congrFun (congrFun h c) c
      simp [Matrix.mul_apply, Fin.sum_univ_three] at this
      linarith
    rcases three_sq_eq_one _ _ _ hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨0, h0, fun r' hr' => by fin_cases r' <;> simp_all⟩
    · exact ⟨1, h1, fun r' hr' => by fin_cases r' <;> simp_all⟩
    · exact ⟨2, h2, fun r' hr' => by fin_cases r' <;> simp_all⟩
  choose σ hσ1 hσ0 using hcol
  have hinj : Function.Injective σ := by
    intro c c' hcc
    by_contra hne
    have := congrFun (congrFun h c) c'
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne, Finset.sum_eq_single (σ c)] at this
    · simp only [Matrix.transpose_apply] at this
      rcases mul_eq_zero.mp this with h0 | h0
      · have := hσ1 c; rw [h0] at this; simp at this
      · have := hσ1 c'; rw [← hcc, h0] at this; simp at this
    · intro r _ hr
      simp [hσ0 c r hr]
    · simp
  have hs : ∀ c, M (σ c) c = 1 ∨ M (σ c) c = -1 :=
    fun c => (abs_eq (by norm_num)).mp (hσ1 c)
  refine ⟨⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj),
    fun c => if M (σ c) c = 1 then 1 else -1⟩, ?_⟩
  ext r c
  rw [toMatrix_apply]
  simp only [Equiv.ofBijective_apply]
  by_cases hr : σ c = r
  · subst hr
    rcases hs c with h1 | h1 <;> simp [h1]
  · simp [hr, hσ0 c r (Ne.symm hr)]

/-- **G1.** `SO(3, ℤ) = cubeGroup`: an integer matrix `M` satisfies `Mᵀ * M = 1` and `det M = 1`
iff it is the matrix of one of the 24 elements of `cubeGroup`. -/
theorem int_SO3_iff_cubeGroup (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (Mᵀ * M = 1 ∧ M.det = 1) ↔ ∃ g ∈ cubeGroup, g.toMatrix = M := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, rfl⟩ := exists_signedPerm_of_orthogonal M h1
    exact ⟨g, h2, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨toMatrix_orthogonal g, hg⟩

/-! ### Casting integer matrices to `ℝ` -/

theorem castR_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply]

theorem castR_one : (1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j
  simp [Matrix.one_apply]

theorem castR_det (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp

theorem castR_injective :
    Function.Injective (fun A : Matrix (Fin 3) (Fin 3) ℤ => A.map (Int.cast : ℤ → ℝ)) :=
  Matrix.map_injective Int.cast_injective

/-! ### G2: rotations preserving the vertices of the cube -/

/-- The 8 vertices `(±1, ±1, ±1)` of the cube `[-1, 1]³`. -/
def cubeVertices : Set (Fin 3 → ℝ) := {v | ∀ i, v i = 1 ∨ v i = -1}

/-- A signed permutation matrix maps cube vertices to cube vertices. -/
theorem signedPerm_mulVec_mem (g : SignedPerm) (v : Fin 3 → ℝ) (hv : v ∈ cubeVertices) :
    (g.toMatrix.map (Int.cast : ℤ → ℝ)).mulVec v ∈ cubeVertices := by
  intro r
  have key : (g.toMatrix.map (Int.cast : ℤ → ℝ)).mulVec v r =
      ((g.sign (g.perm.symm r) : ℤ) : ℝ) * v (g.perm.symm r) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, toMatrix_apply]
    rw [Finset.sum_eq_single (g.perm.symm r)]
    · simp
    · intro b _ hb
      have : g.perm b ≠ r := by
        intro h; apply hb; rw [← h]; simp
      simp [this]
    · simp
  rw [key]
  rcases Int.units_eq_one_or (g.sign (g.perm.symm r)) with h | h <;>
    rcases hv (g.perm.symm r) with h' | h' <;> simp [h, h']

/-- If `R` maps cube vertices to cube vertices, its entries lie in `{1, 0, -1}`. -/
theorem entry_of_preserves (R : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ v ∈ cubeVertices, R.mulVec v ∈ cubeVertices) (r c : Fin 3) :
    R r c = 1 ∨ R r c = 0 ∨ R r c = -1 := by
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  have h1 := h (fun _ => 1) (fun _ => Or.inl rfl) r
  have h2 := h (fun k => if k = c then 1 else -1)
    (fun k => by by_cases hk : k = c <;> simp [hk]) r
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
  rcases hc3 with rfl | rfl | rfl <;> simp at h1 h2 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)

/-- **G2.** A rotation `R ∈ SO(3, ℝ)` maps the vertex set of the cube into itself iff it is the
matrix of an element of `cubeGroup`. -/
theorem preserves_vertices_iff (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (∀ v ∈ cubeVertices, R.mulVec v ∈ cubeVertices) ↔
      ∃ g ∈ cubeGroup, R = g.toMatrix.map (Int.cast : ℤ → ℝ) := by
  constructor
  · intro h
    have hent : ∀ r c, ∃ m : ℤ, R r c = (m : ℝ) := by
      intro r c
      rcases entry_of_preserves R h r c with e | e | e
      · exact ⟨1, by simp [e]⟩
      · exact ⟨0, by simp [e]⟩
      · exact ⟨-1, by simp [e]⟩
    choose M hM using hent
    have hRM : R = (Matrix.of M).map (Int.cast : ℤ → ℝ) := by
      ext r c
      simp [hM]
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hR
    obtain ⟨ho, hd⟩ := hR
    have hRtR : Rᵀ * R = 1 := by
      have := ho
      rw [Matrix.mem_orthogonalGroup_iff'] at this
      exact this
    have h1 : (Matrix.of M)ᵀ * Matrix.of M = 1 := by
      apply castR_injective
      show ((Matrix.of M)ᵀ * Matrix.of M).map (Int.cast : ℤ → ℝ) = (1 : Matrix _ _ ℤ).map _
      rw [castR_mul, Matrix.transpose_map, ← hRM, hRtR, castR_one]
    have h2 : (Matrix.of M).det = 1 := by
      have := castR_det (Matrix.of M)
      rw [← hRM, hd] at this
      exact_mod_cast this.symm
    obtain ⟨g, hg, hgM⟩ := (int_SO3_iff_cubeGroup (Matrix.of M)).mp ⟨h1, h2⟩
    exact ⟨g, hg, by rw [hgM]; exact hRM⟩
  · rintro ⟨g, -, rfl⟩ v hv
    exact signedPerm_mulVec_mem g v hv

/-! ### G3: the symmetry group of the cube, as a subgroup of `SO(3, ℝ)` -/

theorem castR_mem_SO3 (g : SignedPerm) (hg : g ∈ cubeGroup) :
    g.toMatrix.map (Int.cast : ℤ → ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff', ← Matrix.transpose_map, ← castR_mul, toMatrix_orthogonal,
      castR_one]
  · rw [castR_det, (mem_cubeGroup_iff g).mp hg]; simp

/-- The embedding of the cube group into `SO(3, ℝ)`. -/
def cubeToSO3 : cubeGroup →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun g := ⟨g.1.toMatrix.map (Int.cast : ℤ → ℝ), castR_mem_SO3 g.1 g.2⟩
  map_one' := Subtype.ext (by
    show ((1 : SignedPerm).toMatrix).map (Int.cast : ℤ → ℝ) = 1
    rw [toMatrix_one, castR_one])
  map_mul' a b := Subtype.ext (by
    show ((a.1 * b.1).toMatrix).map (Int.cast : ℤ → ℝ) =
      a.1.toMatrix.map (Int.cast : ℤ → ℝ) * b.1.toMatrix.map (Int.cast : ℤ → ℝ)
    rw [toMatrix_mul, castR_mul])

theorem cubeToSO3_val (g : cubeGroup) :
    (cubeToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) = g.1.toMatrix.map (Int.cast : ℤ → ℝ) := rfl

theorem cubeToSO3_injective : Function.Injective cubeToSO3 := by
  intro a b h
  apply Subtype.ext
  apply toMatrix_injective
  apply castR_injective
  exact congrArg Subtype.val h

/-- **The rotation group of the cube**: the rotations in `SO(3, ℝ)` that map the vertex set
`(±1, ±1, ±1)` into itself. -/
def cubeSymmetryGroup : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {R | ∀ v ∈ cubeVertices, R.1.mulVec v ∈ cubeVertices}
  mul_mem' {A B} hA hB := fun v hv => by
    show (A.1 * B.1).mulVec v ∈ cubeVertices
    rw [← Matrix.mulVec_mulVec]
    exact hA _ (hB v hv)
  one_mem' := fun v hv => by
    show (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v ∈ cubeVertices
    rw [Matrix.one_mulVec]; exact hv
  inv_mem' {A} hA := by
    obtain ⟨g, hg, hAg⟩ := (preserves_vertices_iff A.1 A.2).mp hA
    have e : A = cubeToSO3 ⟨g, hg⟩ := Subtype.ext hAg
    rw [e, ← map_inv]
    exact fun v hv => signedPerm_mulVec_mem _ v hv

theorem mem_cubeSymmetryGroup_iff (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R ∈ cubeSymmetryGroup ↔ ∀ v ∈ cubeVertices, R.1.mulVec v ∈ cubeVertices := Iff.rfl

theorem cubeSymmetryGroup_eq_range : cubeSymmetryGroup = cubeToSO3.range := by
  ext R
  rw [mem_cubeSymmetryGroup_iff, MonoidHom.mem_range]
  constructor
  · intro h
    obtain ⟨g, hg, e⟩ := (preserves_vertices_iff R.1 R.2).mp h
    exact ⟨⟨g, hg⟩, Subtype.ext e.symm⟩
  · rintro ⟨g, rfl⟩
    exact fun v hv => signedPerm_mulVec_mem g.1 v hv

/-- **G3.** The 24 determinant-one signed permutations are isomorphic, as a group, to the group
of rotations of `ℝ³` preserving the vertices of the cube. -/
noncomputable def cubeEquiv : cubeGroup ≃* cubeSymmetryGroup :=
  (MonoidHom.ofInjective cubeToSO3_injective).trans
    (MulEquiv.subgroupCongr cubeSymmetryGroup_eq_range.symm)

theorem cubeEquiv_val (g : cubeGroup) :
    ((cubeEquiv g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      g.1.toMatrix.map (Int.cast : ℤ → ℝ) := rfl

/-- The rotation group of the cube has exactly 24 elements. -/
theorem natCard_cubeSymmetryGroup : Nat.card cubeSymmetryGroup = 24 := by
  rw [← Nat.card_congr cubeEquiv.toEquiv, Nat.card_eq_fintype_card]
  convert card_cubeGroup

end PrimeRotations
