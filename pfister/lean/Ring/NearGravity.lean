import Ring.NearJets
import Ring.NearMetric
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

theorem near_gravity_patch (hr : 1 ≤ r) (hj : NearJets hs r x u b)
    (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (ε : ℝ) (t : E → ℝ) (W : E → XY → XY) (i j : Index) :
    let G := fun y => physicalBranch hs r (u y) (b y)
    let P := fun y => movedPoint (canonicalChart hs) (u y)
    ∀ᶠ z in 𝓝 x, LocalPatch hs 4 r z (fun y p =>
      einsteinSource (δ y) ε (t y) (W y) (G y) (P y p) i j -
      spatialMatterRhs (δ y) ε (t y) (W y) (G y) (P y p) i j) := by
  intro G P
  have hm := near_patch_metric (H := fun y p => G y (P y p)) hr hd h0
    (show ∀ᶠ z in 𝓝 x, ∀ i j, LocalPatch hs 1 r z (fun y p => G y (P y p) i j) from
      Filter.Eventually.mono hj fun _ h => h.1)
  unfold NearJets at hj
  filter_upwards [hj,hm,hd] with z ⟨_,hD,hK⟩ ⟨hi,hg⟩ hδ
  let I := fun y p => (trialMetric (δ y) (G y) (P y p))⁻¹
  have ht := patch_trace (G := G) (I := I) (P := P) hg hK i j
  have hq := patch_quadRic (G := G) (I := I) (P := P) hi hD i j
  apply (ht.add (hq.scale ((contDiffAt_const (c := (2:ℝ))).mul (hδ.pow 2)))).congr
  filter_upwards with y
  funext p
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,einsteinSource,candidate,I]
  ring


end Dust.Spectral.Spatial
