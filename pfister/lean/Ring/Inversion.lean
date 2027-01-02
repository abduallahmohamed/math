import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
Banach-space continuation in the two inversions of the dust-ring manuscript.

The field, motion and Newtonian residuals are inputs. The smoothness estimates, the
identification at zero strength and the Newtonian isomorphism are separate obligations.
-/
open scoped Topology ContDiff
open Filter

namespace Dust.Inversion

variable {P B X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The zero-strength right-hand side is independent of the field variable locally.
Derive the identity partial derivative and solve for a locally unique smooth field. -/
theorem field_branch {F : P × B → B} {p : P} {b : B}
    (smooth : ContDiffAt ℝ ∞ F (p, b))
    (slice : ∀ᶠ y in 𝓝 b, F (p, y) = y - b) :
    ∃ φ : P → B, φ p = b ∧ ContDiffAt ℝ ∞ φ p ∧
      (∀ᶠ q in 𝓝 p, F (q, φ q) = 0) ∧
      (∀ᶠ z in 𝓝 (p, b), F z = 0 ↔ φ z.1 = z.2) := by
  have hz : F (p, b) = 0 := slice.self_of_nhds.trans (sub_self b)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have H := (smooth.differentiableAt hn).hasFDerivAt.comp b
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p b)
  have D : HasFDerivAt (F ∘ fun y => (p, y)) (ContinuousLinearMap.id ℝ B) b :=
    ((hasFDerivAt_id (𝕜 := ℝ) b).sub_const b).congr_of_eventuallyEq slice
  have inv : ((fderiv ℝ F (p, b)).comp (ContinuousLinearMap.inr ℝ P B)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ B, D.unique H⟩
  refine ⟨smooth.implicitFunction hn inv, smooth.implicitFunction_apply_self hn inv,
    smooth.contDiffAt_implicitFunction hn inv, ?_, ?_⟩
  · simpa only [hz] using smooth.eventually_apply_implicitFunction hn inv
  · simpa only [hz] using smooth.eventually_apply_eq_iff_implicitFunction hn inv

/-- Continue a simple zero of the zero-strength residual. Only the germ of the
equation in the zero-strength slice matters for identifying the derivative. -/
theorem motion_branch {M : ℝ × X → Y} {N : X → Y} {x : X}
    (smooth : ContDiffAt ℝ ∞ M (0, x))
    (slice : ∀ᶠ y in 𝓝 x, M (0, y) = N y)
    (zero : N x = 0) (iso : (fderiv ℝ N x).IsInvertible) :
    ∃ ψ : ℝ → X, ψ 0 = x ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      (∀ᶠ δ in 𝓝 0, M (δ, ψ δ) = 0) ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), x), M q = 0 ↔ ψ q.1 = q.2) := by
  have hz : M (0, x) = 0 := slice.self_of_nhds.trans zero
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have H := (smooth.differentiableAt hn).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
  have hEq : (M ∘ fun y => (0, y)) =ᶠ[𝓝 x] N := slice
  have inv : ((fderiv ℝ M (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)).IsInvertible := by
    rw [← H.fderiv, hEq.fderiv_eq]
    exact iso
  refine ⟨smooth.implicitFunction hn inv, smooth.implicitFunction_apply_self hn inv,
    smooth.contDiffAt_implicitFunction hn inv, ?_, ?_⟩
  · simpa only [hz] using smooth.eventually_apply_implicitFunction hn inv
  · simpa only [hz] using smooth.eventually_apply_eq_iff_implicitFunction hn inv

/-- Solve the field and motion equations together. The Newtonian limit is needed
only along solutions of the field equation. The last clause gives local uniqueness
of the *pair*, for use when comparing different regularity levels. -/
theorem coupled_branch {F : (ℝ × X) × B → B} {M : (ℝ × X) × B → Y}
    {N : X → Y} {x : X} {b : B}
    (fieldSmooth : ContDiffAt ℝ ∞ F ((0, x), b))
    (fieldSlice : ∀ᶠ y in 𝓝 b, F ((0, x), y) = y - b)
    (motionSmooth : ContDiffAt ℝ ∞ M ((0, x), b))
    (newton : ∀ᶠ z in 𝓝 (x, b), F ((0, z.1), z.2) = 0 → M ((0, z.1), z.2) = N z.1)
    (zero : N x = 0) (iso : (fderiv ℝ N x).IsInvertible) :
    ∃ ψ : ℝ → X, ∃ β : ℝ → B, ψ 0 = x ∧ β 0 = b ∧
      ContDiffAt ℝ ∞ ψ 0 ∧ ContDiffAt ℝ ∞ β 0 ∧
      (∀ᶠ δ in 𝓝 0, F ((δ, ψ δ), β δ) = 0 ∧ M ((δ, ψ δ), β δ) = 0) ∧
      (∀ᶠ z in 𝓝 (((0 : ℝ), x), b),
        F z = 0 ∧ M z = 0 ↔ ψ z.1.1 = z.1.2 ∧ β z.1.1 = z.2) := by
  obtain ⟨φ, φ₀, φd, φF, φu⟩ := field_branch fieldSmooth fieldSlice
  let graph : ℝ × X → (ℝ × X) × B := fun q => (q, φ q)
  have graph₀ : graph (0, x) = ((0, x), b) := by simp [graph, φ₀]
  have graphd : ContDiffAt ℝ ∞ graph (0, x) := contDiffAt_id.prodMk φd
  have md : ContDiffAt ℝ ∞ (M ∘ graph) (0, x) :=
    ContDiffAt.comp _ (by rw [graph₀]; exact motionSmooth) graphd
  have iz : Tendsto (fun y : X => ((0 : ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have tg : Tendsto φ (𝓝 (0, x)) (𝓝 b) := φ₀ ▸ φd.continuousAt.tendsto
  have ms : ∀ᶠ y in 𝓝 x, (M ∘ graph) (0, y) = N y := by
    filter_upwards [iz.eventually φF,
      (tendsto_id.prodMk_nhds (tg.comp iz)).eventually newton] with y hy hm
    exact hm hy
  obtain ⟨ψ, ψ₀, ψd, ψM, ψu⟩ := motion_branch md ms zero iso
  let path : ℝ → ℝ × X := fun δ => (δ, ψ δ)
  have path₀ : path 0 = (0, x) := by simp [path, ψ₀]
  have pathd : ContDiffAt ℝ ∞ path 0 := contDiffAt_id.prodMk ψd
  have tp : Tendsto path (𝓝 0) (𝓝 (0, x)) := path₀ ▸ pathd.continuousAt.tendsto
  refine ⟨ψ, φ ∘ path, ψ₀, by rw [Function.comp_apply, path₀, φ₀], ψd,
    ContDiffAt.comp _ (by rw [path₀]; exact φd) pathd, (tp.eventually φF).and ψM, ?_⟩
  have tf : Tendsto Prod.fst (𝓝 (((0 : ℝ), x), b)) (𝓝 (0, x)) := continuousAt_fst
  filter_upwards [φu, tf.eventually ψu] with ⟨⟨δ, y⟩, c⟩ hf hm
  change F ((δ, y), c) = 0 ↔ φ (δ, y) = c at hf
  change M ((δ, y), φ (δ, y)) = 0 ↔ ψ δ = y at hm
  change F ((δ, y), c) = 0 ∧ M ((δ, y), c) = 0 ↔ ψ δ = y ∧ φ (δ, ψ δ) = c
  rw [hf]
  constructor
  · rintro ⟨rfl, he⟩
    exact ⟨hm.mp he, by rw [hm.mp he]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, hm.mpr rfl⟩

section Compatibility

omit [NormedSpace ℝ P] [CompleteSpace P] [NormedSpace ℝ B] [CompleteSpace B] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Compatibility of two Sobolev orders. If upper-level solutions persist under
the continuous inclusions, local uniqueness at the lower level identifies the
two curves on a single neighborhood of zero. -/
theorem agree_on_lower_level {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {F : (ℝ × X) × B → B} {M : (ℝ × X) × B → Y}
    {ψ : ℝ → X} {β : ℝ → B} {x : X} {b : B}
    (unique : ∀ᶠ z in 𝓝 (((0 : ℝ), x), b),
      F z = 0 ∧ M z = 0 ↔ ψ z.1.1 = z.1.2 ∧ β z.1.1 = z.2)
    {i : U → X} {j : V → B} {u : ℝ → U} {v : ℝ → V}
    (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hi : ContinuousAt i (u 0)) (hj : ContinuousAt j (v 0))
    (ix : i (u 0) = x) (jb : j (v 0) = b)
    (compatible : ∀ᶠ δ in 𝓝 0,
      F ((δ, i (u δ)), j (v δ)) = 0 ∧ M ((δ, i (u δ)), j (v δ)) = 0) :
    ∀ᶠ δ in 𝓝 0, ψ δ = i (u δ) ∧ β δ = j (v δ) := by
  have tx : Tendsto (i ∘ u) (𝓝 0) (𝓝 x) := by
    rw [← ix]
    exact (hi.comp hu).tendsto
  have tb : Tendsto (j ∘ v) (𝓝 0) (𝓝 b) := by
    rw [← jb]
    exact (hj.comp hv).tendsto
  filter_upwards [((tendsto_id.prodMk_nhds tx).prodMk_nhds tb).eventually unique,
    compatible] with δ h hδ
  exact h.mp hδ

/-- Extract arbitrarily small positive strengths with positive spin parameter,
as needed to exclude the Newtonian endpoint itself. -/
theorem positive_strength {F : (ℝ × X) × B → B} {M : (ℝ × X) × B → Y}
    {ψ : ℝ → X} {β : ℝ → B} {spin : X → ℝ}
    (data : ContinuousAt ψ 0) (hs : ContinuousAt spin (ψ 0))
    (pos : 0 < spin (ψ 0))
    (sol : ∀ᶠ δ in 𝓝 0, F ((δ, ψ δ), β δ) = 0 ∧ M ((δ, ψ δ), β δ) = 0)
    {bound : ℝ} (hb : 0 < bound) :
    ∃ δ : ℝ, 0 < δ ∧ δ < bound ∧ 0 < spin (ψ δ) ∧
      F ((δ, ψ δ), β δ) = 0 ∧ M ((δ, ψ δ), β δ) = 0 := by
  have sp := (hs.comp data).tendsto.eventually (lt_mem_nhds pos)
  have near : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < bound ∧ 0 < spin (ψ δ) ∧
      F ((δ, ψ δ), β δ) = 0 ∧ M ((δ, ψ δ), β δ) = 0 :=
    (gt_mem_nhds hb).and (sp.and sol)
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hp.and (near.filter_mono nhdsWithin_le_nhds)).exists

/-- A symmetry of the field equation fixing the base field and preserving
the data fixes the solved field. It suffices for the data to be symmetric
along a single continuous parameter path. -/
theorem symmetry_of_unique {F : P × B → B} {p : P} {b : B} {φ : P → B}
    (base : φ p = b) (cont : ContinuousAt φ p)
    (sol : ∀ᶠ q in 𝓝 p, F (q, φ q) = 0)
    (unique : ∀ᶠ z in 𝓝 (p, b), F z = 0 ↔ φ z.1 = z.2)
    {σ : B → B} (hs : ContinuousAt σ b) (fix : σ b = b)
    {A : Type*} {l : Filter A} {q : A → P} (tq : Tendsto q l (𝓝 p))
    (sym : ∀ᶠ a in l, F (q a, φ (q a)) = 0 → F (q a, σ (φ (q a))) = 0) :
    ∀ᶠ a in l, φ (q a) = σ (φ (q a)) := by
  have tφ : Tendsto φ (𝓝 p) (𝓝 b) := base ▸ cont.tendsto
  have tσ : Tendsto σ (𝓝 b) (𝓝 b) := by simpa only [fix] using hs.tendsto
  filter_upwards [(tq.prodMk_nhds (tσ.comp (tφ.comp tq))).eventually unique,
    tq.eventually sol, sym] with a ha hf hσ
  exact ha.mp (hσ hf)

end Compatibility

/-- Conditional existence of a simultaneous zero of the two residuals at
arbitrarily small positive strength, with positive spin. -/
theorem small_strength_solution {F : (ℝ × X) × B → B} {M : (ℝ × X) × B → Y}
    {N : X → Y} {x : X} {b : B} {spin : X → ℝ}
    (fieldSmooth : ContDiffAt ℝ ∞ F ((0, x), b))
    (fieldSlice : ∀ᶠ y in 𝓝 b, F ((0, x), y) = y - b)
    (motionSmooth : ContDiffAt ℝ ∞ M ((0, x), b))
    (newton : ∀ᶠ z in 𝓝 (x, b), F ((0, z.1), z.2) = 0 → M ((0, z.1), z.2) = N z.1)
    (zero : N x = 0) (iso : (fderiv ℝ N x).IsInvertible)
    (hs : ContinuousAt spin x) (pos : 0 < spin x)
    {bound : ℝ} (hb : 0 < bound) :
    ∃ δ : ℝ, ∃ y : X, ∃ c : B, 0 < δ ∧ δ < bound ∧ 0 < spin y ∧
      F ((δ, y), c) = 0 ∧ M ((δ, y), c) = 0 := by
  obtain ⟨ψ, β, ψ₀, _, ψd, _, sol, _⟩ :=
    coupled_branch fieldSmooth fieldSlice motionSmooth newton zero iso
  obtain ⟨δ, hδ⟩ := positive_strength (spin := spin) ψd.continuousAt
    (by rw [ψ₀]; exact hs) (by rw [ψ₀]; exact pos) sol hb
  exact ⟨δ, ψ δ, β δ, hδ⟩

end Dust.Inversion
#print axioms Dust.Inversion.small_strength_solution
#print axioms Dust.Inversion.agree_on_lower_level
#print axioms Dust.Inversion.symmetry_of_unique
