import Ring.DiskReduction
import Ring.FieldBranchAt
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {h : 1 < s}

def SmoothState (h : 1 < s) (w : StateAt h) : Prop :=
  ∃ U : XY → XY, ContDiff ℝ ∞ U ∧ EqOn U (vectorValue h (positionPart h w)) (closedRegion 2)

theorem state_match_near (b : 1 < s-1) (h : 1 < s) :
    ∃ u ∈ 𝓝 (0 : StateAt h), IsOpen u ∧ ∀ z ∈ u, ∀ Y,
      EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2) →
      ∀ᶠ y in 𝓝 ((0:ℝ),z), SmoothState h y.2 → SmoothMatch (stateChart h Y z y) := by
  obtain ⟨η,hη,ht⟩ := smooth_trim b (by norm_num : (0:ℝ) < 1/2)
  let u := {w : StateAt h | ‖positionPart h w‖ < η}
  have hu : IsOpen u := isOpen_lt (positionPart h).continuous.norm continuous_const
  refine ⟨u,hu.mem_nhds (show ‖positionPart h 0‖ < η by simpa using hη),hu,?_⟩
  intro z hz Y hY
  have he : ∀ᶠ y in 𝓝 ((0:ℝ),z), y.2 ∈ u := continuousAt_snd.eventually (hu.mem_nhds hz)
  filter_upwards [he] with y hy
  rintro ⟨U,hU,hq⟩
  obtain ⟨W,hw,hc,ha,ho,hn⟩ := ht _ hy U hU hq
  have eq := ha.trans hq
  have hf (a : XY) (hp : a ∈ closedRegion 2) : W (verticalFlip a) = verticalFlip (W a) := by
    have hp' : verticalFlip a ∈ closedRegion 2 := by simpa [verticalFlip,closedRegion] using hp
    rw [eq hp',eq hp]
    exact y.2.1.property.1 a hp
  obtain ⟨hb,hZ,hf'⟩ := symmetric_baseline (make_baseline hw hc ho hn) hf
  have hg : EqOn (stateChart h Y z y) (vectorValue h (positionPart h y.2)) (closedRegion 2) :=
    turn_agree (V := fun p : ℝ × StateAt h => positionPart h p.2) (x := ((0:ℝ),z)) hY y
  exact ⟨_,hg.trans (hZ.trans eq).symm,hb,hf'⟩

end Dust.Spectral.Spatial
