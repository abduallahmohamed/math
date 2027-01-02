import Ring.FreeNear
import Ring.NearLift
import Ring.NearGravity
import Ring.FreeLaw
import Ring.BranchCenter
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {b : E → Index → Index → weightedSource hs r}

variable {d : ℝ} {bb : 1 < d-1} {Q : E → FreeArgs bb}

private theorem replace_matter (M N A B : ℝ) :
    M + A + B - M + N = N + A + B := by ring

private theorem free_difference (δ ε t : ℝ) (W : XY → XY) (q : FreeArgs bb)
    (H : Metric) (p : Space) (i j : Index) :
    einsteinSource δ ε t W H p i j - spatialMatterRhs δ ε t W H p i j +
      independentMatter δ ε t W (freeVelocity bb q) (freeWeight bb q) H p i j =
    freeSource bb δ ε t W q H p i j :=
  replace_matter (spatialMatterRhs δ ε t W H p i j)
    (independentMatter δ ε t W (freeVelocity bb q) (freeWeight bb q) H p i j)
    (metricTraceD2 H Dust.flat i j p - metricTraceD2 H (trialMetric δ H p)⁻¹ i j p)
    (2 * δ^2 * quadRic H (trialMetric δ H p)⁻¹ i j p)

theorem near_free_branch_rhs {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}
    (hr : 1 ≤ r) (hu : LocalMotion hs r x u) (hj : NearJets hs r x u b)
    (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (hm : ∀ᶠ z in 𝓝 x, FreeCompact hs r z u δ ε t W bb Q b) :
    ∃ A : E → SourceArray hs r, (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ A z) ∧
      (∀ᶠ y in 𝓝 x, branchMetric hs r (u y) (A y) =
        freeSource bb (δ y) ε (t y) (W y) (Q y) (physicalBranch hs r (u y) (b y))) ∧
      ∀ y z, (∀ i j, amplitude hs r (A y i j) = amplitude hs r (A z i j)) → A y = A z := by
  apply near_branch_lift (F := fun y =>
    freeSource bb (δ y) ε (t y) (W y) (Q y) (physicalBranch hs r (u y) (b y))) hr hu
  intro i j
  filter_upwards [near_gravity_patch hr hj hd h0 ε t W i j,hm] with z hg hz
  obtain ⟨A,ha,hA⟩ := hz i j
  let F := fun y p => independentMatter (δ y) ε (t y) (W y) (freeVelocity bb (Q y)) (freeWeight bb (Q y))
    (physicalBranch hs r (u y) (b y)) (movedPoint (canonicalChart hs) (u y) p) i j
  apply (hg.add (compact_patch (f := F) hr ha hA)).congr
  filter_upwards with y
  funext p
  exact free_difference (bb := bb) (δ y) ε (t y) (W y) (Q y)
    (physicalBranch hs r (u y) (b y)) (movedPoint (canonicalChart hs) (u y) p) i j

variable {a : SourceArray hs r} {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}

theorem near_free_rhs (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    (hj : NearJets hs r (x,a) (u ∘ Prod.fst) Prod.snd)
    (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (hm : ∀ᶠ z in 𝓝 (x,a), FreeCompact hs r z (u ∘ Prod.fst) (δ ∘ Prod.fst) ε (t ∘ Prod.fst)
      (W ∘ Prod.fst) bb (Q ∘ Prod.fst) Prod.snd) :
    FreeNearRhs hs r x a u δ ε t W bb Q := by
  have hv : LocalMotion hs r (x,a) (u ∘ Prod.fst) :=
    ⟨hu.1.comp _ contDiffAt_fst,hu.2.1,(show Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) from continuousAt_fst).eventually hu.2.2⟩
  apply near_free_branch_rhs hr hv hj _ h0 hm
  filter_upwards [(show Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) from continuousAt_fst).eventually hd] with z hz
  exact hz.comp z contDiffAt_fst

end Dust.Spectral.Spatial
