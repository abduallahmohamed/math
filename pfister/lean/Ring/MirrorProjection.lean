import Ring.MirrorExtension
import Ring.MirrorMotionLaw
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
variable {h : 1 < s}

def diskAverage (h : 1 < s) : DiskVector h →L[ℝ] DiskVector h :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ (DiskVector h) +
    (diskFlip h).prodMap (-(diskFlip h)))

theorem diskAverage_apply (v : DiskVector h) (p : XY) (hp : p ∈ closedRegion 2) :
    vectorValue h (diskAverage h v) p =
      (1/2 : ℝ) • (vectorValue h v p + verticalFlip (vectorValue h v (verticalFlip p))) := by
  rw [vectorValue,vectorValue,vectorValue,← diskFlip_apply _ _ hp,← diskFlip_apply _ _ hp]
  simp [diskAverage,verticalFlip,diskValue,Prod.smul_mk,mul_add]

theorem diskAverage_mem (v : DiskVector h) : diskAverage h v ∈ mirrorDisk h := by
  intro p hp
  change vectorValue h _ (verticalFlip p) = verticalFlip (vectorValue h _ p)
  rw [diskAverage_apply v (verticalFlip p) (mirror_mem hp),diskAverage_apply _ p hp]
  apply Prod.ext <;> simp [verticalFlip,add_comm]

def projectDisk (h : 1 < s) : DiskVector h →L[ℝ] mirrorDisk h :=
  (diskAverage h).codRestrict (mirrorDisk h) diskAverage_mem

theorem projectDisk_eq {v : DiskVector h} (hv : v ∈ mirrorDisk h) :
    (projectDisk h v).val = v := by
  change diskAverage h v = v
  apply vectorValue_ext
  intro p hp
  rw [diskAverage_apply _ p hp,show vectorValue h v (verticalFlip p) =
    verticalFlip (vectorValue h v p) from hv p hp]
  simp only [verticalFlip,neg_neg,Prod.mk.eta,← two_smul ℝ,smul_smul]
  norm_num

end Dust.Spectral.Spatial
