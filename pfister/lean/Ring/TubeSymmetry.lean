import Ring.BranchSymmetry
import Ring.TraceInteger
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ t : E → ℝ} {a : SourceArray hs r}

def ClassicalSource (B : Metric) : Prop :=
  SourceSymmetry B ∧ SourceSymmetry (poissonMetric B) ∧
    ∀ i j, ContDiff ℝ 2 (fun p => poissonMetric B p i j) ∧
      spaceLap (fun p => poissonMetric B p i j) = (fun p => B p i j)

theorem tube_classical [CompleteSpace E] (hr : 8 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) x)
    (hn : ∃ n : ℕ, s = n) (hg : LabelGeometry hs r x ε W)
    (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
    {φ : E → SourceArray hs r} (hφ : φ x = a) (hc : ContinuousAt φ x)
    (hsrc : ∀ᶠ y in 𝓝 x, SourceLaw (δ y) ε (t y) (W y) (branchMetric hs r (u y) (φ y))) :
    ∀ᶠ y in 𝓝 x, ClassicalSource (branchMetric hs r (u y) (φ y)) := by
  have hm := trial_tube_patch hr he hy hu hw hd h0 hl (meridian_trace_integer hn he hy) hg a
  have ht : Tendsto (fun y => (y,φ y)) (𝓝 x) (𝓝 (x,a)) := by
    rw [← hφ]
    exact tendsto_id.prodMk_nhds hc
  have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  filter_upwards [hsrc,ht.eventually (field_symmetry (by linarith) hu hw hd h0 he hy ha hm),
    hv.eventually (physical_symmetry hs r),hv.eventually (branch_classical hs r)]
    with y h hsym hp hb
  exact ⟨hsym h,hp _ (hsym h),hb _⟩

end Dust.Spectral.Spatial
