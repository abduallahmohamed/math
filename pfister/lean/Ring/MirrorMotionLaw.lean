import Ring.MirrorForceTerm
import Ring.MirrorMatter
import Ring.MirrorForce
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

open Dust.RelMotion
variable {W : XY → XY} {U : Metric} {δ t : ℝ}
set_option maxHeartbeats 800000

theorem mirror_motion (hw : ChartMirror W) (hd : ContDiff ℝ 1 W) (hu : FieldMirror U)
    (δ ε t : ℝ) (p : XY)
    (ha : turnAccel (deform W) (verticalFlip p) = verticalFlip (turnAccel (deform W) p)) :
    regularMotion δ ε t W U (verticalFlip p) = verticalFlip (regularMotion δ ε t W U p) := by
  have hs : speedSq (verticalFlip p) = speedSq p := by simp [speedSq,rad,verticalFlip]
  have hi (x : Space) : (trialMetric δ U (flipSpace x))⁻¹ =
      reflectMetric (trialMetric δ U x)⁻¹ := by
    unfold trialMetric
    rw [hu,reflect_perturbed,mirror_inverse]
  dsimp only [regularMotion]
  rw [hs,ha,mirror_meridian hw,mirror_radius hw,mirror_speed hw hd,hi,hu,
    (reflect_clock _ _ _ _ _).2,mirror_force hu]
  simp [verticalFlip,Prod.smul_mk,add_comm]

theorem mirror_disk_value {h : 1 < s} {f : XY → XY} {V : DiskVector h}
    (hf : ∀ p ∈ closedRegion 2, f (verticalFlip p) = verticalFlip (f p))
    (hv : EqOn (vectorValue h V) f (closedRegion 2)) : V ∈ mirrorDisk h := by
  intro p hp
  rw [hv (mirror_mem hp),hv hp]
  exact hf p hp

end Dust.Spectral.Spatial
