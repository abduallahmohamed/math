import Ring.ShellSource
import Ring.ShellGraph
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 260000

open Filter Topology
variable {s : ℝ}

def sourcePair (hs : 3/2 < s-1) : (sourceSpace hs × Shells) →L[ℝ] (Coeff × Shells) :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (sourceSpace hs).subtypeL).prodMap (.id ℝ Shells)

def weightedSource (hs : 3/2 < s-1) (r : ℝ) : Submodule ℝ (sourceSpace hs × Shells) :=
  (shellSpace hs 4 r).comap (sourcePair hs).toLinearMap

instance weightedGroup (hs : 3/2 < s-1) (r : ℝ) : NormedAddCommGroup (weightedSource hs r) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := sourceSpace hs × Shells) (weightedSource hs r)

instance weightedNormed (hs : 3/2 < s-1) (r : ℝ) : NormedSpace ℝ (weightedSource hs r) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := sourceSpace hs × Shells) (weightedSource hs r)

theorem weightedSource_closed (hs : 3/2 < s-1) (r : ℝ) :
    IsClosed (weightedSource hs r : Set (sourceSpace hs × Shells)) :=
  (shellSpace_closed hs 4 r).preimage (sourcePair hs).continuous

instance weightedSource_complete (hs : 3/2 < s-1) (r : ℝ) :
    CompleteSpace (weightedSource hs r) :=
  @IsClosed.completeSpace_coe _ _ _ _ (weightedSource_closed hs r)

def amplitude (hs : 3/2 < s-1) (r : ℝ) : weightedSource hs r →L[ℝ] spatialAmp :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((sourceSpace hs).subtypeL.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (weightedSource hs r).subtypeL))

theorem weighted_bands (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ T : weightedSource hs r →L[ℝ] Shells, ∀ b,
      SourceBands hs (dyad r) (amplitude hs r b) (T b) := by
  obtain ⟨A,hA⟩ := source_widen hs hr
  refine ⟨A.comp ((sourcePair hs).comp (weightedSource hs r).subtypeL),fun b =>
    hA b.val.1 b.val.2 ?_⟩
  intro j p hl hu
  have h : sourcePair hs b.val ∈ shellSpace hs 4 r := b.property
  exact (h j p hl hu).trans (source_rescale hs 4 (dyad r j) b.val.1 p)

end Dust.Spectral.Spatial
