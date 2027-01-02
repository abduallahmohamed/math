import Ring.PatchMatter
import Ring.MatterSupport
import Ring.TubeTransport
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ t : E → ℝ} {W : E → XY → XY} {b : E → SourceArray hs r}

def TubeLabels (hs : 3/2 < s-1) (x : E) (u : E → Motion hs) (ε : ℝ) (W : E → XY → XY) :=
  ∀ᶠ y in 𝓝 x, Function.Bijective (deform (W y)) ∧ (∀ a, 3 < rad a → W y a = 0) ∧
    ∀ p, movedPoint (canonicalChart hs) (u y) p =
      revolve ε (deform (W y)) (revolve ε (undo (W x)) p)

theorem compact_matter (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hb : ContDiffAt ℝ ∞ b x) (hd : ContDiffAt ℝ ∞ δ x)
    (hρ : LocalPatch hs 0 r x (fun y p =>
      spatialScaledDensity (δ y) ε (t y) (W y) (physicalBranch hs r (u y) (b y))
        (movedPoint (canonicalChart hs) (u y) p)))
    (hv : ∀ i, LocalPatch hs 0 r x (fun y p =>
      (candidate (δ y) ε (t y) (W y) (physicalBranch hs r (u y) (b y))).u
        (movedPoint (canonicalChart hs) (u y) p) i)) :
    CompactMatter hs r x u δ ε t W b := by
  let P := fun y => movedPoint (canonicalChart hs) (u y)
  let G := fun y => physicalBranch hs r (u y) (b y)
  have hr' : 1 ≤ r := by linarith
  have hH := (branch_patches (b := b) hr' hu
    (fun k l => contDiffAt_pi.mp (contDiffAt_pi.mp hb k) l)).1
  have hg (i j) : LocalPatch hs 0 r x (fun y p => trialMetric (δ y) (G y) (P y p) i j) := by
    have hc := (localPatch_one hs hr' x).scale (contDiffAt_const (c := RelMotion.flat i j))
    apply (hc.add (((hH i j).forget_weight hr').scale (hd.pow 2))).congr
    filter_upwards with y
    funext p
    simp [trialMetric,RelMotion.perturbed,P,G,physicalBranch]

  intro i j
  let F := fun y p => spatialMatterRhs (δ y) ε (t y) (W y) (G y) (P y p) i j
  have hf : LocalPatch hs 0 r x F := patch_matter
    (G := fun y p => trialMetric (δ y) (G y) (P y p))
    (V := fun y p => (candidate (δ y) ε (t y) (W y) (G y)).u (P y p)) hg hv hρ i j
  have hz : ∀ᶠ y in 𝓝 x, ∀ p, r ≤ radial p → F y p = 0 := by
    filter_upwards [hw,hu.2.2] with y hy ho
    intro p hp
    have h : P y p = p := by simp [P,movedPoint,ho p (by linarith)]
    unfold F
    rw [h,spatialMatterRhs_far he hy.1 hy.2.1 _ _ _ (hr.trans hp)]
    rfl
  obtain ⟨A,ha,hA⟩ := patch_compact_core hf hr' hz
  exact ⟨A,ha,hA.and hz⟩

end Dust.Spectral.Spatial
