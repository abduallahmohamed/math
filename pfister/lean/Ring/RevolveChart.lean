import Ring.RevolveBox
import Ring.RevolveSmooth
import Ring.CoordinateBranch
noncomputable section
open Dust.Finite Dust.Clock Set
open scoped ContDiff
namespace Dust.Spectral

def spaceFlip (x : Space) : Space := ![x 0,x 1,-x 2]

lemma revolve_flip (ε : ℝ) {F : XY → XY}
    (hf : ∀ p, F (verticalFlip p) = verticalFlip (F p)) (x : Space) :
    revolve ε F (spaceFlip x) = spaceFlip (revolve ε F x) := by
  have hp : sectionAt ε (spaceFlip x) = verticalFlip (sectionAt ε x) := by
    simp [sectionAt,cylR,spaceFlip,verticalFlip,neg_div]
  have hr : cylR (spaceFlip x) = cylR x := rfl
  unfold revolve
  rw [hp,hr,hf]
  ext i
  fin_cases i <;> simp [spaceFlip,verticalFlip]

structure SpatialChart (P Q : Space → Space) : Prop where
  forward : ContDiff ℝ ∞ P
  backward : ContDiff ℝ ∞ Q
  left : Function.LeftInverse Q P
  right : Function.RightInverse Q P
  outside : ∀ x ∉ fixedBox, P x = x ∧ Q x = x
  axial : ∀ θ x, P (spin θ x) = spin θ (P x)
  reflection : ∀ x, P (spaceFlip x) = spaceFlip (P x)

theorem spatial_chart {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {W : XY → XY}
    (hw : BaselineChart W) (hs : ∀ p, W (verticalFlip p) = verticalFlip (W p)) :
    SpatialChart (revolve ε (deform W)) (revolve ε (undo W)) := by
  have ho : ∀ p, 3 < rad p → deform W p = p := by
    intro p hp
    simp [deform,hw.outside p hp]
  have hu : ∀ p, 3 < rad p → undo W p = p := by
    intro p hp
    simpa only [ho p hp] using hw.small.left p
  refine ⟨revolve_smooth he (contDiff_id.add hw.smooth) ho,
    revolve_smooth he hw.inverse hu,revolve_left he hw.small.left ho,
    revolve_left he hw.small.right hu,fun _ hx =>
      ⟨revolve_outside he ho hx,revolve_outside he hu hx⟩,
    revolve_spin _ _,revolve_flip ε ?_⟩
  intro p
  simp only [deform,hs]
  simp [verticalFlip,add_comm]
end Dust.Spectral
