import Ring.ChartReplace
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

open Dust.RelMotion
variable {W : XY → XY} {δ t : ℝ} {U : Metric}

theorem chart_matter (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W) (hy : ChartOK Y)
    (h : EqOn W Y (closedRegion 2)) (δ t : ℝ) (U : Metric) :
    spatialMatterRhs δ ε t W U = spatialMatterRhs δ ε t Y U := by
  funext p
  by_cases ha : rad (undo W (sectionAt ε p)) < 1
  · have hl := chart_undo hw hy h ha
    have hg := chart_germ h ha
    have hv : (candidate δ ε t W U).u p = (candidate δ ε t Y U).u p := by
      change extendVelocity ε W _ p = extendVelocity ε Y _ p
      simp only [extendVelocity,cutLabel,ringVelocity,onRing,Function.comp_apply,
        radiusAt,atMeridian,sectionVelocity,← hl,hg.self_of_nhds,hg.fderiv_eq (𝕜:=ℝ)]
    have hr : spatialScaledDensity δ ε t W U p = spatialScaledDensity δ ε t Y U p := by
      simp only [spatialScaledDensity,spatialDensity,← chart_section he hw,← chart_section he hy,
        onRing,Function.comp_apply,radiusAt,atMeridian,sectionVelocity,areaAt,
        ← hl,hg.self_of_nhds,hg.fderiv_eq (𝕜:=ℝ)]
    simp only [spatialMatterRhs,hv,hr]
    rfl
  have hb : 1 ≤ rad (undo Y (sectionAt ε p)) := by
    by_contra! hq
    exact ha (by rwa [← chart_undo hy hw h.symm hq])
  have hz {Z : XY → XY} (hz : ChartOK Z) (hr : 1 ≤ rad (undo Z (sectionAt ε p))) :
      spatialMatterRhs δ ε t Z U p = 0 := by
    have hd : spatialScaledDensity δ ε t Z U p = 0 := by
      unfold spatialScaledDensity spatialDensity
      rw [← chart_section he hz]
      change density _ / _ = 0
      rw [show density (undo Z (sectionAt ε p)) = 0 from normalizedWeight_spec.1.vacuum _ hr,zero_div]
    ext i j
    simp [spatialMatterRhs,matterRhs,hd]
  exact (hz hw (le_of_not_gt ha)).trans (hz hy hb).symm

theorem chart_source (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W) (hy : ChartOK Y)
    (h : EqOn W Y (closedRegion 2)) (hs : SourceLaw δ ε t W U) :
    SourceLaw δ ε t Y U := by
  refine hs.trans ?_
  unfold einsteinSource
  rw [chart_matter he hw hy h]
  rfl

end Dust.Spectral.Spatial
