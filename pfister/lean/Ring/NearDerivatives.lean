import Ring.NearSolve
import Ring.NearWeighted
import Ring.FieldPatch
import Ring.WeightedBridge

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s : ℝ}

theorem near_hessian_graph (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) (i k : Fin 3) :
    ∃ A : Motion hs × weightedSource hs r → Coeff × Shells,
      (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ A z) ∧
      (∀ z, (A z).1 = hessianSolve hs (forgetShells hs r z) i k) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
        ∀ b, A (u,b) ∈ shellSpace hs 3 r := by
  obtain ⟨H,hd,he⟩ := near_weighted_hessian hs hr i k
  refine ⟨fun z => (hessianSolve hs (forgetShells hs r z) i k,H z),?_,fun _ => rfl,?_⟩
  · intro b
    have ht : Tendsto (forgetShells hs r) (𝓝 (0,b)) (𝓝 (0,b.val.1)) :=
      (forgetShells hs r).continuous.continuousAt
    filter_upwards [ht.eventually (near_hessianSolve_smooth hs b.val.1),hd b] with z hz hdz
    have h := contDiffAt_pi.mp (contDiffAt_pi.mp hz i) k
    exact (h.comp (f := forgetShells hs r) z (by unfold forgetShells; fun_prop)).prodMk
      hdz
  filter_upwards [he,hessianSolve_eq hs] with u hu hx
  intro hfix b
  exact onRing_graph hs hs 3 (fixed_outside hs hr u hfix)
    (hx b.val.1 i k) (hu hfix b)

theorem near_gradient_graph (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) (i : Fin 3) :
    ∃ A : Motion hs × weightedSource hs r → Coeff × Shells,
      (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ A z) ∧
      (∀ z, (A z).1 = gradientSolve hs (forgetShells hs r z) i) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
        ∀ b, A (u,b) ∈ shellSpace (by linarith : 3/2 < s) 2 r := by
  obtain ⟨H,hd,he⟩ := near_weighted_newton hs hr
  let D := (diff (s-1+2) i).compLeftContinuousBounded ℕ
  refine ⟨fun z => (gradientSolve hs (forgetShells hs r z) i,D (H z)),?_,fun _ => rfl,?_⟩
  · intro b
    have ht : Tendsto (forgetShells hs r) (𝓝 (0,b)) (𝓝 (0,b.val.1)) :=
      (forgetShells hs r).continuous.continuousAt
    filter_upwards [ht.eventually (near_gradientSolve_smooth hs b.val.1),hd b] with z hz hdz
    have h := contDiffAt_pi.mp hz i
    exact (h.comp (f := forgetShells hs r) z (by unfold forgetShells; fun_prop)).prodMk
      (D.contDiff.contDiffAt.comp z hdz)
  filter_upwards [he,gradientSolve_eq hs] with u hu hx
  intro hfix b
  apply onRing_graph hs _ 2 (fixed_outside hs hr u hfix)
    (f := partialD i.succ (physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b))))
  · exact hx b.val.1 i
  intro j p hl h
  simp only [D,ContinuousLinearMap.compLeftContinuousBounded_apply]
  convert (hu hfix b j p hl h).2 i using 2
  ring_nf

variable {r : ℝ}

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
theorem near_patch_gradient (hs : 3/2 < s-1) (hr : 1 ≤ r) (i : Fin 3) :
    ∃ A : Motion hs × weightedSource hs r → Pieces, (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ A z) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
        ∀ b, Patch hs 2 r (A (u,b))
          (partialD i.succ (physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b))) ∘
            movedPoint (canonicalChart hs) u) := by
  obtain ⟨A,hd,he,hg⟩ := near_gradient_graph hs hr i
  refine ⟨patchLower s ∘ A,fun b => (hd b).mono fun z hz =>
    (patchLower s).contDiff.contDiffAt.comp z hz,?_⟩
  filter_upwards [hg,gradientSolve_eq hs] with u hu hx
  intro hfix b
  apply patch_lower hs
  apply patch_graph _ (hu hfix b)
  intro p
  rw [he]
  exact hx b.val.1 i p

/-- Represent the physical Hessian in moving coordinates at the source order. -/
theorem near_patch_hessian (hs : 3/2 < s-1) (hr : 1 ≤ r) (i k : Fin 3) :
    ∃ A : Motion hs × weightedSource hs r → Pieces, (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ A z) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
        ∀ b, Patch hs 3 r (A (u,b))
          (partialD k.succ (partialD i.succ
            (physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b)))) ∘
              movedPoint (canonicalChart hs) u) := by
  obtain ⟨A,hd,he,hg⟩ := near_hessian_graph hs hr i k
  refine ⟨A,hd,?_⟩
  filter_upwards [hg,hessianSolve_eq hs] with u hu hx
  intro hfix b
  apply patch_graph _ (hu hfix b)
  intro p
  rw [he]
  exact hx b.val.1 i k p

end Dust.Spectral.Spatial
