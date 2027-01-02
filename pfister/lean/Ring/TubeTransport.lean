import Ring.RevolveInverse

open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {ε : ℝ} {W : XY → XY}

/-- A spatial lift of an injective meridional map fixed outside the disk
respects the section coordinates, including on the rotation axis. -/
private lemma lift_section (he : ε ∈ Ioc (0:ℝ) (1/24)) {F : XY → XY}
    (hi : Function.Injective F) (ho : ∀ a, 3 < rad a → F a = a) (x : Space) :
    F (sectionAt ε x) = sectionAt ε (revolve ε F x) := by
  by_cases h : 3 < rad (sectionAt ε x)
  · rw [revolve_fixed he.1 (ho _ h),ho _ h]
  have hx := scaled_positive he (le_of_not_gt h)
  have hp := scaled_positive he (inside_of_fixed hi ho (le_of_not_gt h))
  obtain ⟨θ,hθ⟩ := section_cylinder he.1 x
  symm
  exact (congrArg (sectionAt ε ∘ revolve ε F) hθ.symm).trans (by
    rw [Function.comp_apply,revolve_cylinder he.1 _ _ hx,sectionAt_cylinder he.1 _ hp])

theorem tube_transport (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : Function.Bijective (deform W))
    (ho : ∀ a, 3 < rad a → W a = 0) (Y : XY → XY) (p : Space) :
    revolve ε (undo W) ((revolve ε (deform W) ∘ revolve ε (undo Y)) p) =
      revolve ε (undo Y) p := by
  have hl : Function.LeftInverse (undo W) (deform W) := Function.leftInverse_invFun hw.injective
  have hf (a : XY) (ha : 3 < rad a) : deform W a = a := by simp [deform,ho a ha]
  exact revolve_left he hl hf (revolve ε (undo Y) p)

theorem tube_transport_section (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : Function.Bijective (deform W))
    (ho : ∀ a, 3 < rad a → W a = 0) (Y : XY → XY) (p : Space) :
    undo W (sectionAt ε ((revolve ε (deform W) ∘ revolve ε (undo Y)) p)) =
      sectionAt ε (revolve ε (undo Y) p) := by
  have hr : Function.RightInverse (undo W) (deform W) := Function.rightInverse_invFun hw.surjective
  have hf (a : XY) (ha : 3 < rad a) : undo W a = a := by
    apply hw.injective
    rw [hr]
    simp [deform,ho a ha]
  rw [lift_section he hr.injective hf,tube_transport he hw ho]

end Dust.Spectral
