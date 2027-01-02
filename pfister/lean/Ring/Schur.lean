import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Schur reduction for the cylinder. The Fredholm alternative on one
frequency suffices, including the augmented translation block. -/
noncomputable section
namespace Dust.Schur

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open ContinuousLinearMap

theorem scalar_surjective [CompleteSpace E] {S : E →L[ℝ] E} {k : ℝ}
    (hk : k ≠ 0) (hc : IsCompactOperator (fun x => S x - k • x))
    (hz : ∀ x, S x = 0 → x = 0) : Function.Surjective S := by
  let K := k • (1 : E →L[ℝ] E) - S
  have hc' : IsCompactOperator K := by
    convert hc.neg using 1
    ext x
    simp [K]
  rcases hc'.hasEigenvalue_or_mem_resolventSet hk with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have eq : K x = k • x := hx.apply_eq_smul
    have sx : S x = 0 := by simpa [K] using eq
    exact (hx.2 (hz x sx)).elim
  · rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at h
    have eq : algebraMap ℝ (E →L[ℝ] E) k - K = S := by
      ext x
      simp [K]
    rw [eq] at h
    exact h.2

variable [CompleteSpace E] [CompleteSpace F]

/-- Eliminate the second block. Only compactness of the deviation on E is needed. -/
theorem block (D : E →L[ℝ] E) (A : F →L[ℝ] E) (B : E →L[ℝ] F)
    {b k : ℝ} (hb : b ≠ 0) (hk : k ≠ 0)
    (hc : IsCompactOperator (fun x => b • D x + A (B x) - k • x))
    (hz : ∀ x y, D x + A y = 0 → B x - b • y = 0 → x = 0 ∧ y = 0) :
    ∃ L : (E × F) ≃L[ℝ] (E × F), ∀ x y, L (x, y) = (D x + A y, B x - b • y) := by
  let P := fst ℝ E F
  let Q := snd ℝ E F
  let M := ((D.comp P) + A.comp Q).prod (B.comp P - b • Q)
  have inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    change (D x + A y, B x - b • y) = (0, 0) at h
    exact Prod.mk.injEq _ _ _ _ |>.mpr (hz x y (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  have solve (x : E) (u : E) (v : F) (eq : b • D x + A (B x) = b • u + A v) :
      D x + A (b⁻¹ • (B x - v)) = u ∧ B x - b • (b⁻¹ • (B x - v)) = v := by
    constructor
    · apply smul_right_injective E hb
      change b • (D x + A (b⁻¹ • (B x - v))) = b • u
      rw [smul_add, ← map_smul A, smul_inv_smul₀ hb, map_sub, ← add_sub_assoc, eq,
        add_sub_cancel_right]
    · simp [smul_inv_smul₀ hb]
  have sur : Function.Surjective M := by
    let S := b • D + A.comp B
    have ss : Function.Surjective S := by
      refine scalar_surjective hk hc ?_
      intro x hx
      have h := solve x 0 0 (by simpa using (show b • D x + A (B x) = 0 from hx))
      exact (hz x _ h.1 h.2).1
    rintro ⟨u, v⟩
    obtain ⟨x, hx⟩ := ss (b • u + A v)
    exact ⟨(x, b⁻¹ • (B x - v)), Prod.ext (solve x u v hx).1 (solve x u v hx).2⟩
  exact ⟨ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur), fun _ _ => rfl⟩

/-- The pair (j, 2-j) for j ≤ -1 has a bounded inverse as soon as the
ODE argument has killed its kernel and the localized compactness lemma holds. -/
theorem negative_pair (A : F →L[ℝ] E) (B : E →L[ℝ] F) (j : ℝ) (hj : j ≤ -1)
    (hc : IsCompactOperator (fun x => A (B x) - x))
    (hz : ∀ x y, (-(j^2)) • x + A y = 0 → B x - (2-j)^2 • y = 0 → x = 0 ∧ y = 0) :
    ∃ L : (E × F) ≃L[ℝ] (E × F), ∀ x y, L (x, y) =
      ((-(j^2)) • x + A y, B x - (2-j)^2 • y) := by
  have h1 : 1 ≤ j^2 := by nlinarith
  have h2 : 9 ≤ (2-j)^2 := by nlinarith
  have hk : 1 - (2-j)^2 * j^2 ≠ 0 := by nlinarith
  apply block ((-(j^2)) • (1 : E →L[ℝ] E)) A B (by linarith) hk _ hz
  convert hc using 1
  ext x
  change (2-j)^2 • ((-(j^2)) • x) + A (B x) - (1 - (2-j)^2 * j^2) • x = A (B x) - x
  module

/-- Schur complement for the enlarged pair of frequencies 0 and 2. The
extra variable is the spin parameter and the added equation is centering. -/
theorem augmented_pair (A : F →L[ℝ] E) (B : E →L[ℝ] F) (p : E) (c : E →L[ℝ] ℝ)
    (hc : IsCompactOperator (fun x => A (B x) - x))
    (hz : ∀ x y (t : ℝ), t • p + A y = 0 → B x - (4 : ℝ) • y = 0 →
      c x = 0 → x = 0 ∧ t = 0 ∧ y = 0) :
    ∃ L : ((E × ℝ) × F) ≃L[ℝ] ((E × ℝ) × F), ∀ x t y, L ((x,t),y) =
      ((t • p + A y, c x), B x - (4 : ℝ) • y) := by
  let P := fst ℝ E ℝ
  let Q := snd ℝ E ℝ
  let R := inl ℝ E ℝ
  let J := inr ℝ E ℝ
  let D := (Q.smulRight p).prod (c.comp P)
  let A' := R.comp A
  let B' := B.comp P
  have compactR : IsCompactOperator (_root_.id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  have cc : IsCompactOperator (fun x => (4 : ℝ) • D x + A' (B' x) - (1 : ℝ) • x) := by
    have h1 := (hc.comp_clm P).clm_comp R
    have h2 := (compactR.comp_clm Q).clm_comp (toSpanSingleton ℝ ((4 : ℝ) • p, (0 : ℝ)))
    have h3 := (compactR.comp_clm ((4 : ℝ) • (c.comp P) - Q)).clm_comp J
    convert (h1.add h2).add h3 using 1
    ext ⟨x,t⟩
    · simp [D, A', B', P, Q, R, J, smul_comm t (4 : ℝ)]
      module
    · simp [D, A', B', P, Q, R, J]
  have zz : ∀ x y, D x + A' y = 0 → B' x - (4 : ℝ) • y = 0 → x = 0 ∧ y = 0 := by
    rintro ⟨x,t⟩ y h k
    have h' : t • p + A y = 0 ∧ c x = 0 := by
      simpa [D, A', R, P, Q, Prod.mk_add_mk, Prod.mk_eq_zero] using h
    obtain ⟨rfl,rfl,rfl⟩ := hz x y t h'.1 k h'.2
    exact ⟨rfl,rfl⟩
  obtain ⟨L,hL⟩ := block D A' B' (by norm_num) one_ne_zero cc zz
  refine ⟨L, fun x t y => ?_⟩
  rw [hL]
  simp [D, A', B', R, P, Q, Prod.mk_add_mk]

/-- The unaugmented kernel consists only of translations. The mean
functional annihilates its image and takes the value -1 on the spin
variation. The centering constraint is normalized to 1 on translation.
No cokernel dimension or index hypothesis is required. -/
theorem centered_inverse (A : F →L[ℝ] E) (B : E →L[ℝ] F)
    (p e : E) (c : E →L[ℝ] ℝ) (mean : (E × F) →L[ℝ] ℝ)
    (hc : IsCompactOperator (fun x => A (B x) - x))
    (kernel : ∀ x y, A y = 0 → B x - (4 : ℝ) • y = 0 →
      ∃ r : ℝ, x = r • e ∧ y = 0)
    (ann : ∀ x y, mean (A y, B x - (4 : ℝ) • y) = 0)
    (spin : mean (p, 0) = -1) (center : c e = 1) :
    ∃ L : ((E × ℝ) × F) ≃L[ℝ] ((E × ℝ) × F), ∀ x t y, L ((x,t),y) =
      ((t • p + A y, c x), B x - (4 : ℝ) • y) := by
  apply augmented_pair A B p c hc
  intro x y t h k hc'
  have q : t • (p, (0 : F)) + (A y, B x - (4 : ℝ) • y) = 0 := by
    ext <;> simp [h, k]
  have ht := congrArg mean q
  simp only [map_add, map_smul, ann, spin, map_zero, smul_eq_mul, mul_neg_one,
    add_zero, neg_eq_zero] at ht
  subst t
  rw [zero_smul, zero_add] at h
  obtain ⟨r,hr,hy⟩ := kernel x y h k
  rw [hr, map_smul, center, smul_eq_mul, mul_one] at hc'
  exact ⟨by rw [hr, hc', zero_smul], rfl, hy⟩

end Dust.Schur

#print axioms Dust.Schur.negative_pair
#print axioms Dust.Schur.centered_inverse
