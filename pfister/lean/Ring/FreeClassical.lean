import Ring.TubeSymmetry
import Ring.FreeAssembly
import Ring.FreeUnique
import Ring.FreeSymmetry
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ t : E → ℝ} {a : SourceArray hs r}

variable {d : ℝ} {bb : 1 < d-1} {Q : E → FreeArgs bb}

theorem free_field_symmetry [CompleteSpace E]
    (hr : 1 ≤ r) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hbase : ∀ H, freeSource bb 0 ε (t x) (W x) (Q x) H = sourceLimit ε (W x))
    (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
    (hm : FreeTrialPatch hs r x a u δ ε t W bb Q) :
    ∀ᶠ y in 𝓝 (x,a), FreeLaw bb (δ y.1) ε (t y.1) (W y.1) (Q y.1)
        (branchMetric hs r (u y.1) y.2) → SourceSymmetry (branchMetric hs r (u y.1) y.2) := by
  obtain ⟨φ,_,_,heq,hinv⟩ := free_field_unique_invariant hr hu hd h0 hbase ha hm
  have hp : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  have hv : Tendsto (u ∘ Prod.fst) (𝓝 (x,a)) (𝓝 0) :=
    (show Tendsto u (𝓝 x) (𝓝 0) from hu.2.1 ▸ hu.1.continuousAt.tendsto).comp hp
  have hφ : ∀ᶠ q in 𝓝 x, SourceSymmetry (branchMetric hs r (u q) (φ q)) := by
    apply hinv _ _ (symmetrySpace_closed hs r)
    · have hbase : a ∈ symmetrySpace hs r := by
        change SourceSymmetry (branchMetric hs r 0 a)
        rw [ha]
        exact sourceLimit_symmetry _ _
      filter_upwards [hp.eventually (tube_pullback_symmetry hu hw)] with y h
      rw [h y.2]
      exact ⟨fun h' => by simpa using (symmetrySpace hs r).add_mem h' hbase,
        fun h' => (symmetrySpace hs r).sub_mem h' hbase⟩
    · filter_upwards [hv.eventually (branch_classical hs r),hv.eventually (physical_symmetry hs r)]
        with y hf hh
      intro h
      exact free_source_symmetry (hh y.2 h) (fun i j => (hf y.2 i j).1) _ _ _ _ (Q y.1)
  filter_upwards [heq,hp.eventually hφ] with y h k
  intro hy'
  rw [h.mp hy']
  exact k

theorem free_classical [CompleteSpace E] (hr : 1 ≤ r)
    (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hbase : ∀ H, freeSource bb 0 ε (t x) (W x) (Q x) H = sourceLimit ε (W x))
    (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
    (hm : FreeTrialPatch hs r x a u δ ε t W bb Q)
    {φ : E → SourceArray hs r} (hφ : φ x = a) (hc : ContinuousAt φ x)
    (hsrc : ∀ᶠ y in 𝓝 x, FreeLaw bb (δ y) ε (t y) (W y) (Q y) (branchMetric hs r (u y) (φ y))) :
    ∀ᶠ y in 𝓝 x, ClassicalSource (branchMetric hs r (u y) (φ y)) := by
  have ht : Tendsto (fun y => (y,φ y)) (𝓝 x) (𝓝 (x,a)) := by
    rw [← hφ]
    exact tendsto_id.prodMk_nhds hc
  have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  filter_upwards [hsrc,ht.eventually (free_field_symmetry hr hu hw hd h0 hbase ha hm),
    hv.eventually (physical_symmetry hs r),hv.eventually (branch_classical hs r)]
    with y h hsym hp hb
  exact ⟨hsym h,hp _ (hsym h),hb _⟩

theorem free_tube_classical [CompleteSpace E] (hr : 8 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) x)
    (hn : ∃ n : ℕ, s = n) (hg : LabelGeometry hs r x ε W)
    (hv₁ : LabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).1))
    (hv₂ : LabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).2))
    (hweight : LabelPatch hs r x ε (W x) (fun y => freeWeight bb (Q y)))
    (hbase : ∀ H, freeSource bb 0 ε (t x) (W x) (Q x) H = sourceLimit ε (W x))
    (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
    {φ : E → SourceArray hs r} (hφ : φ x = a) (hc : ContinuousAt φ x)
    (hsrc : ∀ᶠ y in 𝓝 x, FreeLaw bb (δ y) ε (t y) (W y) (Q y) (branchMetric hs r (u y) (φ y))) :
    ∀ᶠ y in 𝓝 x, ClassicalSource (branchMetric hs r (u y) (φ y)) := by
  have hm := free_trial_tube_patch hr he hy hu hw hd h0 hl (meridian_trace_integer hn he hy)
    hg hv₁ hv₂ hweight a
  exact free_classical (by linarith) hu hw hd h0 hbase ha hm hφ hc hsrc

end Dust.Spectral.Spatial
