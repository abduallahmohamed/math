import Ring.FieldAt
open Dust.Finite Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

theorem field_branch_at :
    let h₆ : 1 < ((6:ℕ):ℝ) := by norm_num
    let h₅ : 1 < ((5:ℕ):ℝ) := by norm_num
    let h₄ : 1 < ((4:ℕ):ℝ) := by norm_num
    let b₆ : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    let b₅ : 1 < ((5:ℕ):ℝ)-1 := by norm_num
    let b₄ : 1 < ((4:ℕ):ℝ)-1 := by norm_num
    ∀ u ∈ 𝓝 (0 : motionGraph h₆ × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ he : e ∈ Ioc (0:ℝ) (1/24), ∃ z ∈ u,
        SmoothRoot (n:=3) b₆ (by norm_num) ⟨e,he⟩ z ∧
        SmoothRoot (n:=3) b₅ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₅ (by norm_num) z) ∧
        SmoothRoot (n:=3) b₄ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₄ (by norm_num) z) ∧
        SimpleMirror (n:=3) b₆ (by norm_num) ⟨e,he⟩ z ∧
        SimpleMirror (n:=3) b₅ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₅ (by norm_num) z) ∧
        SimpleMirror (n:=3) b₄ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₄ (by norm_num) z) ∧
        InverseGain h₆ h₅ (by norm_num) (fderiv ℝ (thinResidual (n:=3) b₅ (by norm_num) ⟨e,he⟩)
          (lowerState h₆ h₅ (by norm_num) z)) ∧
        InverseGain h₅ h₄ (by norm_num) (fderiv ℝ (thinResidual (n:=3) b₄ (by norm_num) ⟨e,he⟩)
          (lowerState h₆ h₄ (by norm_num) z)) ∧
        CompatibleGravity (n:=3) (m:=3) b₆ b₅ (by norm_num) (by norm_num) (by norm_num) ⟨e,he⟩
          (referenceInput b₆ + changeShape b₆ (positionPart h₆ z)) ∧
        CompatibleGravity (n:=3) (m:=3) b₅ b₄ (by norm_num) (by norm_num) (by norm_num) ⟨e,he⟩
          (referenceInput b₅ + changeShape b₅ (positionPart h₅ (lowerState h₆ h₅ (by norm_num) z))) ∧
        ∃ W, BaselineChart W ∧ EqOn W (vectorValue h₆ (positionPart h₆ z)) (closedRegion 2) ∧
          NewtonSmooth e z.2 W ∧ (∀ x, W (verticalFlip x) = verticalFlip (W x)) ∧
          FieldAt h₆ (by norm_num) e W z ∧
          FieldAt h₅ (by norm_num) e W (lowerState h₆ h₅ (by norm_num) z) ∧
          FieldAt h₄ (by norm_num) e W (lowerState h₆ h₄ (by norm_num) z) := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  filter_upwards [mirror_branch u hu] with e h
  obtain ⟨he,z,hz,a,b,c,d,f,g,i,j,k,l,W,hw,ha,hn,hr⟩ := h
  refine ⟨he,z,hz,a,b,c,d,f,g,i,j,k,l,W,hw,ha,hn,hr,?_,?_,?_⟩
  · exact field_at _ (by norm_num) ⟨6,rfl⟩ he hw ha hn.2.2.2.1
  · apply field_at _ (by norm_num) ⟨5,rfl⟩ he hw _ b.1.2.2.1
    rw [lower_position]
    intro p hp
    rw [lowerVector_value h₆ h₅ _ _ hp,ha hp]
  · apply field_at _ (by norm_num) ⟨4,rfl⟩ he hw _ c.1.2.2.1
    rw [lower_position]
    intro p hp
    rw [lowerVector_value h₆ h₄ _ _ hp,ha hp]

end Dust.Spectral.Spatial
