import Ring.NearJets
import Ring.NearCompactPatch
import Ring.NearDerivatives
import Ring.BranchLimits
import Ring.QuadraticSources

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {s r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {hs : 3/2 < s-1} {x : E} {u : E → Motion hs}
  {b : E → Index → Index → weightedSource hs r}

private theorem stationary_partial (f : Space → ℝ) : partialD 0 f = fun _ => 0 := by
  have h : spacePart (basis 0) = 0 := by ext i; simp [spacePart,basis]
  funext y
  simp [partialD,h]

private theorem branch_zero (q : ℕ) : LocalPatch hs q r x (fun _ _ => 0) := by
  refine ⟨fun _ => 0,contDiffAt_const,?_⟩
  filter_upwards with y
  simp [Patch,OnRing,rescale]

theorem LocalMotion.near_lift (hu : LocalMotion hs r x u)
    (hdu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    {b : E → weightedSource hs r} (hb : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z)
    {q : ℕ} {F : Motion hs → weightedSource hs r → Space → ℝ}
    (h : ∃ A : Motion hs × weightedSource hs r → Pieces, (∀ c, ∀ᶠ z in 𝓝 (0,c), ContDiffAt ℝ ∞ A z) ∧
      ∀ᶠ v in 𝓝 (0 : Motion hs), (∀ p, r/2 ≤ radial p → (canonicalChart hs).u v p = 0) →
        ∀ c, Patch hs q r (A (v,c)) (F v c)) :
    ∀ᶠ z in 𝓝 x, LocalPatch hs q r z (fun y => F (u y) (b y)) := by
  obtain ⟨A,ha,hA⟩ := h
  have ht : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  have hT : Tendsto (fun y => (u y,b y)) (𝓝 x) (𝓝 (0,b x)) :=
    ht.prodMk_nhds hb.self_of_nhds.continuousAt
  filter_upwards [hT.eventually (ha _),hdu,hb,(ht.eventually hA).eventually_nhds,hu.2.2.eventually_nhds]
    with z hd hv hc hp hq
  refine ⟨fun y => A (u y,b y),hd.comp z (hv.prodMk hc),?_⟩
  filter_upwards [hp,hq] with y hy hz
  exact hy hz _

theorem near_branch_patches (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    (hdu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    (hb : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z) : NearJets hs r x u b := by
  have hc (i j : Index) : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (fun y => b y i j) z :=
    hb.mono fun _ h => contDiffAt_pi.mp (contDiffAt_pi.mp h i) j
  unfold NearJets
  dsimp only
  simp only [Filter.eventually_and,Filter.eventually_all]
  refine ⟨fun i j => ?_,?_,?_⟩
  · exact hu.near_lift hdu (hc i j) (q := 1) (F := fun v c => pulledNewton hs v c.val.1)
      (near_patch_newton hs hr)
  · intro d i j
    cases d using Fin.cases with
    | zero =>
      simp only [stationary_partial]
      exact Eventually.of_forall fun _ => branch_zero 2
    | succ d =>
      exact hu.near_lift hdu (hc i j) (q := 2) (F := atGradient hs r d) (near_patch_gradient hs hr d)
  intro a k i j
  cases a using Fin.cases with
  | zero =>
    simp only [stationary_partial]
    exact Eventually.of_forall fun _ => branch_zero 3
  | succ a =>
    cases k using Fin.cases with
    | zero =>
      simp only [stationary_partial]
      have hz : partialD a.succ (fun _ => 0) = fun _ => 0 := by funext z; simp [partialD]
      simp only [hz]
      exact Eventually.of_forall fun _ => branch_zero 3
    | succ k =>
      exact hu.near_lift hdu (hc i j) (q := 3) (F := atHessian hs r k a) (near_patch_hessian hs hr k a)


end Dust.Spectral.Spatial
