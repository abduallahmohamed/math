import Ring.FieldPatch

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s r : ℝ}

private lemma patch_lower_eval (hs : 3/2 < s-1) (a : Coeff) (p : Domain) :
    sobolevEmbed hs (lower (by linarith : s-1 ≤ s) a) p =
      sobolevEmbed (by linarith : 3/2 < s) a p := by
  obtain ⟨f,hf,he⟩ := sobolevEmbed_represents (by linarith : 3/2 < s) a
  have h := sobolevEmbed_ae hs _ f ((lower_spec (by linarith : s-1 ≤ s) a).trans hf)
  exact congrFun (Measure.eq_of_ae_eq (h.symm.trans he)
    (sobolevEmbed hs _).continuous (sobolevEmbed _ a).continuous) p

private def patchLower (s : ℝ) : Pieces →L[ℝ] Pieces :=
  let D := lower (by linarith : s-1 ≤ s)
  D.prodMap (D.compLeftContinuousBounded ℕ)

private lemma patch_lower (hs : 3/2 < s-1) {q : ℕ} {z : Pieces} {f : Space → ℝ}
    (hz : Patch (by linarith : 3/2 < s) q r z f) : Patch hs q r (patchLower s z) f := by
  constructor
  · intro p hp
    exact (patch_lower_eval hs z.1 p).trans (hz.1 p hp)
  intro j p hl hr
  exact (patch_lower_eval hs (z.2 j) p).trans (hz.2 j p hl hr)

/-- Represent the physical gradient in moving coordinates at the source order. -/
theorem patch_gradient (hs : 3/2 < s-1) (hr : 1 ≤ r) (i : Fin 3) :
    ∃ A : Motion hs × weightedSource hs r → Pieces, (∀ b, ContDiffAt ℝ ∞ A (0,b)) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
        ∀ b, Patch hs 2 r (A (u,b))
          (partialD i.succ (physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b))) ∘
            movedPoint (canonicalChart hs) u) := by
  obtain ⟨A,hd,he,hg⟩ := gradient_graph hs hr i
  refine ⟨patchLower s ∘ A,fun b => (patchLower s).contDiff.contDiffAt.comp _ (hd b),?_⟩
  filter_upwards [hg,gradientSolve_eq hs] with u hu hx
  intro hfix b
  apply patch_lower hs
  apply patch_graph _ (hu hfix b)
  intro p
  rw [he]
  exact hx b.val.1 i p

/-- Represent the physical Hessian in moving coordinates at the source order. -/
theorem patch_hessian (hs : 3/2 < s-1) (hr : 1 ≤ r) (i k : Fin 3) :
    ∃ A : Motion hs × weightedSource hs r → Pieces, (∀ b, ContDiffAt ℝ ∞ A (0,b)) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
        ∀ b, Patch hs 3 r (A (u,b))
          (partialD k.succ (partialD i.succ
            (physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b)))) ∘
              movedPoint (canonicalChart hs) u) := by
  obtain ⟨A,hd,he,hg⟩ := hessian_graph hs hr i k
  refine ⟨A,hd,?_⟩
  filter_upwards [hg,hessianSolve_eq hs] with u hu hx
  intro hfix b
  apply patch_graph _ (hu hfix b)
  intro p
  rw [he]
  exact hx b.val.1 i k p

end Dust.Spectral.Spatial
