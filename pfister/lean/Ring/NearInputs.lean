import Ring.NearGeometry
import Ring.NearTrace
import Ring.NearMatter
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


variable {d : ℝ} {bb : 1 < d-1} {Q : E → FreeArgs bb}

theorem near_tube_inputs (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hdu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    (hb : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z) (ht : MeridianTrace hs ε (W x))
    (hR₀ : NearLabelPatch hs r x ε (W x) (fun y => radiusAt ε (W y)))
    (hJ₀ : NearLabelPatch hs r x ε (W x) (fun y => areaAt (W y)))
    (h₁ : NearLabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).1))
    (h₂ : NearLabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).2)) :
    NearTubeInputs hs r x u ε W bb Q b := by
  have hd : ContDiff ℝ ∞ (radiusAt ε (W x)) := by
    have hx : ContDiff ℝ ∞ (deform (W x)) := contDiff_id.add hy.smooth
    exact contDiff_const.add (contDiff_const.mul hx.fst)
  obtain ⟨R,hR,hp,hi,hr'⟩ := hR₀.positive_extension hr he hy hd
    (fun _ h => meridian_positive hy he h)
  obtain ⟨J,hJ,hq,hj,hj'⟩ := hJ₀.positive_extension hr he hy (areaAt_smooth hy)
    (fun a _ => hy.small.positive a)
  obtain ⟨U,hU,hu'⟩ := h₁
  obtain ⟨V,hV,hv'⟩ := h₂
  choose H hH using near_trace_metric hr he hy hu hw hdu hb ht

  have hn : ∀ᶠ z in 𝓝 x, MatterPatches hs r z R J (fun y p => (U y p,V y p))
      (fun y p i j => H i j y p) := by
    filter_upwards [hR,hJ,hU,hV,eventually_all.mpr fun i =>
      eventually_all.mpr fun j => (hH i j).1] with z a b c d e
    exact ⟨a,b,c,d,e⟩
  have h := hn.self_of_nhds
  refine ⟨R,J,fun y p => (U y p,V y p),fun y p i j => H i j y p,
    ⟨h.radius,h.area,h.v₁,h.v₂,h.metric,hp,fun p => (hq p).ne',hi,hj⟩,hn,?_⟩
  filter_upwards [hr',hj',hu',hv',eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (hH i j).2] with y hyr hyj hyu hyv hyh
  intro p _ ha
  exact ⟨hyr p ha,hyj p ha,Prod.ext (hyu p ha) (hyv p ha),
    Matrix.ext (fun i j => hyh i j p ha)⟩


end Dust.Spectral.Spatial
