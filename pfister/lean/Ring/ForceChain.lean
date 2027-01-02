import Ring.ForceLevels

noncomputable section
open Dust.Finite Dust.Clock Filter Topology
open scoped ContDiff
namespace Dust.Spectral.ForceLevels

variable {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : V →L[ℝ] E} {l : W →L[ℝ] F} {ev : XY → F →L[ℝ] XY}
    {g : XY → E} {r : XY → V} {f : E → F} {u : V → W}
    {G : XY → XY} {k : ℕ} {T : F} {z : E}

/-- Differentiate compatibility on the full high-order input space before
restricting back to the two-dimensional translation parameters. -/
theorem derivative_compatible
    (hf : ContDiffAt ℝ ∞ f (g 0)) (hu : ContDiffAt ℝ ∞ u (r 0))
    (hg : ContinuousAt g 0) (hr : ContinuousAt r 0)
    (hi : ∀ᶠ p in 𝓝 0, g p = j (r p))
    (hc : ∀ᶠ q in 𝓝 (r 0), f (j q) = l (u q)) :
    ∀ᶠ p in 𝓝 0, ∀ v, fderiv ℝ f (g p) (j v) = l (fderiv ℝ u (r p) v) := by
  have he : f ∘ j =ᶠ[𝓝 (r 0)] l ∘ u := hc
  filter_upwards [hi,hr.eventually he.eventuallyEq_nhds,
    hg.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp)),
    hr.eventually ((hu.of_le (m := 1) (by simp)).eventually (by simp))] with p hp ep df du
  rw [hp] at df ⊢
  have h₁ := (df.differentiableAt one_ne_zero).hasFDerivAt.comp (r p) j.hasFDerivAt
  have h₂ := l.hasFDerivAt.comp (r p) (du.differentiableAt one_ne_zero).hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq ep))

/-- A smooth unrestricted force at two adjacent levels supplies the full
translation rule from covariance, a top input split and one linearization. -/
def Translation.ofSmooth
    (hf : ContDiffAt ℝ ∞ f (g 0)) (hu : ContDiffAt ℝ ∞ u (r 0))
    (hg : ContDiffAt ℝ (↑(2*k+2 : ℕ)) g 0) (hr : ContDiffAt ℝ (↑(2*k+1 : ℕ)) r 0)
    (hi : ∀ᶠ p in 𝓝 0, g p = j (r p))
    (hc : ∀ᶠ q in 𝓝 (r 0), f (j q) = l (u q))
    (he : ∀ x, rad x < 2 → ∀ᶠ p in 𝓝 0, ev x (f (g p)) = G (x+p))
    (hs : ∃ v, lap^[k+1] g 0 = z + j v) (hz : fderiv ℝ f (g 0) z = T) :
    Translation l ev G k T := by
  have hd := derivative_compatible hf hu hg.continuousAt hr.continuousAt hi hc
  refine {
    Low := E
    High := V
    inc := j
    input := g
    output := f ∘ g
    weak := fun p => fderiv ℝ f (g p)
    strong := fun p => fderiv ℝ u (r p)
    dWeak := ?_
    dStrong := ?_
    compatible := hd
    dOutput := (hf.of_le (WithTop.coe_le_coe.mpr le_top)).comp 0 hg
    dInput := hg
    gain := ⟨r,hr,hi⟩
    first := ?_
    read := he
    principal := principal_of_split (A := fun p => fderiv ℝ f (g p))
      (B := fun p => fderiv ℝ u (r p)) hd hz hs }
  · exact (hf.fderiv_right (WithTop.coe_le_coe.mpr le_top)).comp 0 (hg.of_le (by exact_mod_cast (show 2*k+1 ≤ 2*k+2 by omega)))
  · exact (hu.fderiv_right (WithTop.coe_le_coe.mpr le_top)).comp 0 hr
  · filter_upwards [near_diff hg,
      hg.continuousAt.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))]
      with p dp df
    intro v
    unfold dir
    rw [fderiv_comp p (df.differentiableAt one_ne_zero) dp]
    rfl

end Dust.Spectral.ForceLevels
