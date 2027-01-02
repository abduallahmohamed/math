import Ring.BranchRhs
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

def NearJets (hs : 3/2 < s-1) (r : ℝ) (x : E) (u : E → Motion hs)
    (b : E → SourceArray hs r) : Prop :=
    let G := fun y => poissonMetric (branchMetric hs r (u y) (b y))
    let P := fun y => movedPoint (canonicalChart hs) (u y)
    ∀ᶠ z in 𝓝 x, (∀ i j, LocalPatch hs 1 r z (fun y p => G y (P y p) i j)) ∧
    (∀ d i j, LocalPatch hs 2 r z (fun y p => partialD d (fun z => G y z i j) (P y p))) ∧
    (∀ a k i j, LocalPatch hs 3 r z
      (fun y p => partialD a (partialD k (fun z => G y z i j)) (P y p)))

end Dust.Spectral.Spatial
