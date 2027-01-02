import Ring.MirrorPullback
import Ring.MirrorPoisson
import Ring.MirrorEinstein
import Ring.SolvedTube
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

theorem field_mirror [CompleteSpace E]
    (hr : 1 ≤ r) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
    (hmw : ∀ᶠ y in 𝓝 x, ChartMirror (W y)) (hcd : ∀ᶠ y in 𝓝 x, ContDiff ℝ 1 (W y))
    (hm : TrialMatterPatch hs r x a u δ ε t W) :
    ∀ᶠ y in 𝓝 (x,a), SourceLaw (δ y.1) ε (t y.1) (W y.1)
        (branchMetric hs r (u y.1) y.2) → FieldMirror (branchMetric hs r (u y.1) y.2) := by
  obtain ⟨φ,_,_,heq,hinv⟩ := field_unique_invariant hr hu hd h0 he hy ha hm
  have hp : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  have hv : Tendsto (u ∘ Prod.fst) (𝓝 (x,a)) (𝓝 0) :=
    (show Tendsto u (𝓝 x) (𝓝 0) from hu.2.1 ▸ hu.1.continuousAt.tendsto).comp hp
  have hφ : ∀ᶠ q in 𝓝 x, FieldMirror (branchMetric hs r (u q) (φ q)) := by
    apply hinv _ _ (mirrorSpace_closed hs r)
    · have hbase : a ∈ mirrorSpace hs r := by
        change FieldMirror (branchMetric hs r 0 a)
        rw [ha]
        exact mirror_limit he hy hmw.self_of_nhds
      filter_upwards [hp.eventually (tube_pullback_mirror hu hw hmw)] with y h
      rw [h y.2]
      exact ⟨fun h' => by simpa using (mirrorSpace hs r).add_mem h' hbase,
        fun h' => (mirrorSpace hs r).sub_mem h' hbase⟩
    · filter_upwards [hv.eventually (branch_decay_local hs r),hp.eventually hw,
        hp.eventually hmw,hp.eventually hcd] with y hdec hlabel hflip hreg
      intro h
      obtain ⟨C,hc,hB⟩ := hdec y.2
      exact mirror_einstein hflip hlabel.1 hreg (mirror_poisson hc hB h) _ _ _
  filter_upwards [heq,hp.eventually hφ] with y h k
  intro hy'
  rw [h.mp hy']
  exact k

end Dust.Spectral.Spatial
