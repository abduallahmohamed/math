import Ring.PatchMetric
import Ring.PatchTrace
import Ring.PatchRicci
import Ring.BranchDerivatives
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {b : E → Index → Index → weightedSource hs r}

abbrev physicalBranch (hs : 3/2 < s-1) (r : ℝ) (v : Motion hs)
    (a : Index → Index → weightedSource hs r) :=
  poissonMetric (branchMetric hs r v a)

theorem gravity_patch (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    (hb : ∀ i j, ContDiffAt ℝ ∞ (fun y => b y i j) x)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (ε : ℝ) (t : E → ℝ) (W : E → XY → XY) (i j : Index) :
    let G := fun y => physicalBranch hs r (u y) (b y)
    let P := fun y => movedPoint (canonicalChart hs) (u y)
    LocalPatch hs 4 r x (fun y p =>
      einsteinSource (δ y) ε (t y) (W y) (G y) (P y p) i j -
      spatialMatterRhs (δ y) ε (t y) (W y) (G y) (P y p) i j) := by
  intro G P
  obtain ⟨hH,hD,hK⟩ := branch_patches (b := b) hr hu hb
  obtain ⟨hi,hg⟩ := patch_metric (H := fun y p => G y (P y p)) hr hd h0 hH
  let I := fun y p => (trialMetric (δ y) (G y) (P y p))⁻¹
  have ht := patch_trace (G := G) (I := I) (P := P) hg hK i j
  have hq := patch_quadRic (G := G) (I := I) (P := P) hi hD i j
  apply (ht.add (hq.scale ((contDiffAt_const (c := (2:ℝ))).mul (hd.pow 2)))).congr
  filter_upwards with y
  funext p
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,einsteinSource,candidate,I]
  ring

end Dust.Spectral.Spatial
