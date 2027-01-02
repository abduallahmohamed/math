import Ring.MirrorLabels
import Ring.MirrorSpeed

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion
namespace Dust.Spectral.Spatial
variable {W : XY → XY} {U : Metric}
set_option maxHeartbeats 600000

theorem mirror_meridian (hw : ChartMirror W) (ε : ℝ) (p : XY) :
    atMeridian ε W (verticalFlip p) = flipSpace (atMeridian ε W p) := by
  funext i
  fin_cases i <;> simp only [atMeridian,hw.deform_flip] <;> simp [verticalFlip,flipSpace]

theorem mirror_radius (hw : ChartMirror W) (ε : ℝ) (p : XY) :
    radiusAt ε W (verticalFlip p) = radiusAt ε W p := by
  rw [radiusAt,hw.deform_flip]
  rfl

theorem mirror_onRing (hw : ChartMirror W) (hu : FieldMirror U) (ε : ℝ) (p : XY) :
    onRing ε W U (verticalFlip p) = reflectMetric (onRing ε W U p) := by
  simp only [onRing,Function.comp_apply,mirror_meridian hw,hu (atMeridian ε W p)]

theorem mirror_ringVelocity (hw : ChartMirror W) (hd : ContDiff ℝ 1 W)
    (hu : FieldMirror U) (δ ε t : ℝ) (p : XY) :
    ringVelocity δ ε t W U (verticalFlip p) = reflectFuture (ringVelocity δ ε t W U p) := by
  unfold ringVelocity
  rw [mirror_radius hw,mirror_speed hw hd,mirror_onRing hw hu,reflect_fourVelocity]

theorem mirror_velocity (hw : ChartMirror W) (hb : Function.Bijective (deform W))
    (hd : ContDiff ℝ 1 W) (hu : FieldMirror U) (δ ε t : ℝ) (x : Space) :
    (candidate δ ε t W U).u (flipSpace x) = reflectFuture ((candidate δ ε t W U).u x) := by
  have hc (p : XY) : velocityCut (verticalFlip p) = velocityCut p := by
    simp [velocityCut,verticalFlip]
  change extendVelocity ε W (ringVelocity δ ε t W U) (flipSpace x) =
    reflectFuture (extendVelocity ε W (ringVelocity δ ε t W U) x)
  simp only [extendVelocity,cutLabel,section_flip,hw.undo_flip hb,hc,mirror_radius hw,
    mirror_ringVelocity hw hd hu]
  funext i
  fin_cases i <;> simp [flipSpace,reflectFuture,futureSign,neg_div]
  ring

theorem mirror_scaledDensity (hw : ChartMirror W) (hb : Function.Bijective (deform W))
    (hd : ContDiff ℝ 1 W) (hu : FieldMirror U) (δ ε t : ℝ) (x : Space) :
    spatialScaledDensity δ ε t W U (flipSpace x) = spatialScaledDensity δ ε t W U x := by
  simp only [spatialScaledDensity,spatialDensity,revolve_flip ε (hw.undo_flip hb),
    section_flip,mirror_radius hw,mirror_onRing hw hu,mirror_speed hw hd,mirror_area hw hd,
    mirror_density,scaledDensity,massFactor,reflect_perturbed,reflect_det,(reflect_clock _ _ _ _ _).1]

theorem mirror_matter (hw : ChartMirror W) (hb : Function.Bijective (deform W))
    (hd : ContDiff ℝ 1 W) (hu : FieldMirror U) (δ ε t : ℝ) :
    FieldMirror (spatialMatterRhs δ ε t W U) := by
  intro x
  have hg : (candidate δ ε t W U).g (flipSpace x) = reflectMetric ((candidate δ ε t W U).g x) := by
    change perturbed δ (U (flipSpace x)) = reflectMetric (perturbed δ (U x))
    rw [hu x,reflect_perturbed]
  apply Matrix.ext
  intro i j
  change matterRhs _ _ _ i j = futureSign i * futureSign j * matterRhs _ _ _ i j
  rw [hg,mirror_velocity hw hb hd hu,mirror_scaledDensity hw hb hd hu]
  unfold matterRhs
  rw [reflect_lower,reflect_lower]
  unfold reflectMetric
  ring

end Dust.Spectral.Spatial
