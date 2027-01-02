import Ring.WeightedHessian
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

theorem onRing_graph {t : ℝ} (hs : 3/2 < s-1) (ht : 3/2 < t) (q : ℕ) {r : ℝ}
    {u : Motion hs} (hu : FixedBand hs (dyad r) u) {x : Coeff} {a : Shells} {f : Space → ℝ}
    (hx : ∀ p : Domain, sobolevEmbed ht x p = (f (movedPoint (canonicalChart hs) u p.ofLp) : ℂ))
    (ha : ∀ j, OnRing ht q (dyad r j) f (a j)) : (x,a) ∈ shellSpace ht q r := by
  intro j p hl hr
  change sobolevEmbed ht (a j) p = dyad r j ^ q • sobolevEmbed ht x (dyad r j • p)
  have hp : p.ofLp ∈ band := ⟨by linarith,by linarith⟩
  rw [ha j p hl hr,hx,WithLp.ofLp_smul,hu j _ hp,rescale,Complex.real_smul,Complex.ofReal_mul]

def forgetShells (hs : 3/2 < s-1) (r : ℝ) :
    (Motion hs × weightedSource hs r) →L[ℝ] (Motion hs × sourceSpace hs) :=
  (ContinuousLinearMap.id ℝ (Motion hs)).prodMap
    ((ContinuousLinearMap.fst ℝ _ _).comp (weightedSource hs r).subtypeL)

theorem hessian_graph (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) (i k : Fin 3) :
    ∃ A : Motion hs × weightedSource hs r → Coeff × Shells,
      (∀ b, ContDiffAt ℝ ∞ A (0,b)) ∧
      (∀ z, (A z).1 = hessianSolve hs (forgetShells hs r z) i k) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
        ∀ b, A (u,b) ∈ shellSpace hs 3 r := by
  obtain ⟨H,hd,he⟩ := weighted_hessian hs hr i k
  refine ⟨fun z => (hessianSolve hs (forgetShells hs r z) i k,H z),?_,fun _ => rfl,?_⟩
  · intro b
    have h := contDiffAt_pi.mp (contDiffAt_pi.mp (hessianSolve_smooth hs b.val.1) i) k
    have hL : ContDiffAt ℝ ∞ (forgetShells hs r) (0,b) := by
      unfold forgetShells
      fun_prop
    exact (h.comp (f := forgetShells hs r) (0,b) hL).prodMk (hd b)
  filter_upwards [he,hessianSolve_eq hs] with u hu hx
  intro hfix b
  exact onRing_graph hs hs 3 (fixed_outside hs hr u hfix)
    (hx b.val.1 i k) (hu hfix b)

theorem gradient_graph (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) (i : Fin 3) :
    ∃ A : Motion hs × weightedSource hs r → Coeff × Shells,
      (∀ b, ContDiffAt ℝ ∞ A (0,b)) ∧
      (∀ z, (A z).1 = gradientSolve hs (forgetShells hs r z) i) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
        ∀ b, A (u,b) ∈ shellSpace (by linarith : 3/2 < s) 2 r := by
  obtain ⟨H,hd,he⟩ := weighted_newton hs hr
  let D := (diff (s-1+2) i).compLeftContinuousBounded ℕ
  refine ⟨fun z => (gradientSolve hs (forgetShells hs r z) i,D (H z)),?_,fun _ => rfl,?_⟩
  · intro b
    have h := contDiffAt_pi.mp (gradientSolve_smooth hs b.val.1) i
    have hL : ContDiffAt ℝ ∞ (forgetShells hs r) (0,b) := by
      unfold forgetShells
      fun_prop
    exact (h.comp (f := forgetShells hs r) (0,b) hL).prodMk
      (D.contDiff.contDiffAt.comp _ (hd b))
  filter_upwards [he,gradientSolve_eq hs] with u hu hx
  intro hfix b
  apply onRing_graph hs _ 2 (fixed_outside hs hr u hfix)
    (f := partialD i.succ (physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b))))
  · exact hx b.val.1 i
  intro j p hl h
  simp only [D,ContinuousLinearMap.compLeftContinuousBounded_apply]
  convert (hu hfix b j p hl h).2 i using 2
  ring_nf

end Dust.Spectral.Spatial
