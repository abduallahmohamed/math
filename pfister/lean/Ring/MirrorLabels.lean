import Ring.FieldMirror

noncomputable section
open Dust.Finite Dust.Clock
namespace Dust.Spectral.Spatial

variable {W : XY → XY}

theorem ChartMirror.deform_flip (h : ChartMirror W) (p : XY) :
    deform W (verticalFlip p) = verticalFlip (deform W p) := by
  rw [deform,h p,deform]
  simp [verticalFlip,add_comm]

theorem ChartMirror.undo_flip (h : ChartMirror W) (hb : Function.Bijective (deform W))
    (p : XY) : undo W (verticalFlip p) = verticalFlip (undo W p) := by
  have hi : Function.RightInverse (undo W) (deform W) := Function.rightInverse_invFun hb.2
  apply hb.1
  rw [h.deform_flip,hi p,hi (verticalFlip p)]

theorem cylR_flip (x : Space) : cylR (flipSpace x) = cylR x := by
  simp [cylR,flipSpace]

theorem section_flip (ε : ℝ) (x : Space) :
    sectionAt ε (flipSpace x) = verticalFlip (sectionAt ε x) := by
  rw [sectionAt,cylR_flip]
  simp [verticalFlip,sectionAt,flipSpace,neg_div]

theorem revolve_flip (ε : ℝ) {F : XY → XY}
    (h : ∀ p, F (verticalFlip p) = verticalFlip (F p)) (x : Space) :
    revolve ε F (flipSpace x) = flipSpace (revolve ε F x) := by
  simp only [revolve,section_flip,h,cylR_flip]
  funext i
  fin_cases i <;> simp [flipSpace,verticalFlip]

end Dust.Spectral.Spatial
