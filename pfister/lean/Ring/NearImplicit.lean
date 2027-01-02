import Mathlib.Analysis.Calculus.ImplicitContDiff

open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {P B Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {φ : P → B} {x : P}

/-- A continuous solution has a smooth germ wherever the vertical derivative
is invertible. Only continuity at the center is needed to start the argument. -/
theorem near_implicit_invertible {F : P × B → Y}
    (hs : ∀ᶠ z in 𝓝 (x,φ x), ContDiffAt ℝ ∞ F z)
    (hc : ContinuousAt φ x) (hz : ∀ᶠ y in 𝓝 x, F (y,φ y) = 0)
    (hd : (fderiv ℝ (fun b => F (x,b)) (φ x)).IsInvertible) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let D := fun z => (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ P B)
  have smooth {p : P} (hp : ContDiffAt ℝ ∞ F (p,φ p))
      (hi : (D (p,φ p)).IsInvertible) (hφ : ContinuousAt φ p)
      (he : ∀ᶠ y in 𝓝 p, F (y,φ y) = 0) : ContDiffAt ℝ ∞ φ p := by
    apply (hp.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
    have ht : Tendsto (fun y => (y,φ y)) (𝓝 p) (𝓝 (p,φ p)) :=
      tendsto_id.prodMk_nhds hφ.tendsto
    filter_upwards [ht.eventually (hp.eventually_apply_eq_iff_implicitFunction hn hi),he]
      with y hy h
    exact (hy.mp (h.trans he.self_of_nhds.symm)).symm
  have h := hs.self_of_nhds
  have hD : (D (x,φ x)).IsInvertible := by
    have H := (h.differentiableAt hn).hasFDerivAt.comp (φ x)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (φ x))
    unfold D
    rw [← H.fderiv]
    exact hd
  have hφ := smooth h hD hc hz
  have hcont : ContinuousAt D (x,φ x) :=
    (h.continuousAt_fderiv hn).clm_comp continuousAt_const
  have ht : Tendsto (fun y => (y,φ y)) (𝓝 x) (𝓝 (x,φ x)) :=
    tendsto_id.prodMk_nhds hc.tendsto
  filter_upwards [ht.eventually hs,ht.eventually (hcont.eventually hD.eventually_nhds),
    (hφ.of_le (m := 1) (by simp)).eventually (by simp),hz.eventually_nhds] with y hy hi hc' hz'
  exact smooth hy hi hc'.continuousAt hz'

variable {F : P × B → B}

theorem near_implicit (hs : ∀ᶠ z in 𝓝 (x,φ x), ContDiffAt ℝ ∞ F z)
    (hc : ContinuousAt φ x) (hz : ∀ᶠ y in 𝓝 x, F (y,φ y) = 0)
    (hd : fderiv ℝ (fun b => F (x,b)) (φ x) = ContinuousLinearMap.id ℝ B) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y :=
  near_implicit_invertible hs hc hz ⟨ContinuousLinearEquiv.refl ℝ B,hd.symm⟩

theorem near_implicit_slice (hs : ∀ᶠ z in 𝓝 (x,φ x), ContDiffAt ℝ ∞ F z)
    (hc : ContinuousAt φ x) (hz : ∀ᶠ y in 𝓝 x, F (y,φ y) = 0)
    (hd : ∀ᶠ b in 𝓝 (φ x), F (x,b) = b - φ x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y := by
  apply near_implicit hs hc hz
  exact (((hasFDerivAt_id (𝕜 := ℝ) (φ x)).sub_const (φ x)).congr_of_eventuallyEq hd).fderiv

end Dust.Spectral.Spatial
