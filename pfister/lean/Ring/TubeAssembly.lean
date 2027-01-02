import Ring.TraceMetric
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {b : E → SourceArray hs r}


theorem tube_inputs (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hb : ContDiffAt ℝ ∞ b x) (ht : MeridianTrace hs ε (W x))
    (hg : LabelGeometry hs r x ε W) : TubeInputs hs r x u ε W b := by
  have hd : ContDiff ℝ ∞ (radiusAt ε (W x)) := by
    have hx : ContDiff ℝ ∞ (deform (W x)) := contDiff_id.add hy.smooth
    exact contDiff_const.add (contDiff_const.mul hx.fst)
  obtain ⟨R,hR,hp,hi,hr'⟩ := hg.radius.positive_extension hr he hy hd
    (fun _ h => meridian_positive hy he h)
  obtain ⟨J,hJ,hq,hj,hj'⟩ := hg.area.positive_extension hr he hy (areaAt_smooth hy)
    (fun a _ => hy.small.positive a)
  obtain ⟨U,hU,hu'⟩ := hg.v₁
  obtain ⟨V,hV,hv'⟩ := hg.v₂
  choose H hH using trace_metric hr he hy hu hw hb ht

  refine ⟨R,J,fun y p => (U y p,V y p),fun y p i j => H i j y p,
    ⟨hR,hJ,hU,hV,fun i j => (hH i j).1,hp,fun p => (hq p).ne',hi,hj⟩,?_⟩
  filter_upwards [hr',hj',hu',hv',eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (hH i j).2] with y hyr hyj hyu hyv hyh
  intro p _ ha
  exact ⟨hyr p ha,hyj p ha,Prod.ext (hyu p ha) (hyv p ha),
    Matrix.ext (fun i j => hyh i j p ha)⟩

end Dust.Spectral.Spatial
