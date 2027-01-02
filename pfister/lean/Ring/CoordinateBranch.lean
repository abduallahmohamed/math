import Ring.SymmetricBaseline
open scoped ContDiff
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

theorem coordinate_branch :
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
        InverseGain h₆ h₅ (by norm_num) (fderiv ℝ (thinResidual (n:=3) b₅ (by norm_num) ⟨e,he⟩)
          (lowerState h₆ h₅ (by norm_num) z)) ∧
        InverseGain h₅ h₄ (by norm_num) (fderiv ℝ (thinResidual (n:=3) b₄ (by norm_num) ⟨e,he⟩)
          (lowerState h₆ h₄ (by norm_num) z)) ∧
        CompatibleGravity (n:=3) (m:=3) b₆ b₅ (by norm_num) (by norm_num) (by norm_num) ⟨e,he⟩
          (referenceInput b₆ + changeShape b₆ (positionPart h₆ z)) ∧
        CompatibleGravity (n:=3) (m:=3) b₅ b₄ (by norm_num) (by norm_num) (by norm_num) ⟨e,he⟩
          (referenceInput b₅ + changeShape b₅ (positionPart h₅ (lowerState h₆ h₅ (by norm_num) z))) ∧
        ∃ W, BaselineChart W ∧ EqOn W (vectorValue h₆ (positionPart h₆ z)) (closedRegion 2) ∧
          NewtonSmooth e z.2 W ∧ ∀ x, W (verticalFlip x) = verticalFlip (W x) := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  obtain ⟨η,hη,ht⟩ := smooth_trim b₆ (by norm_num : (0:ℝ) < 1/2)
  have hs : ∀ᶠ z in 𝓝 0, ‖positionPart h₆ z‖ < η :=
    (positionPart h₆).continuous.continuousAt.norm.eventually
      (gt_mem_nhds (by rwa [map_zero,norm_zero] : ‖positionPart h₆ 0‖ < η))
  filter_upwards [interior_branch _ (inter_mem hu hs)] with e he
  obtain ⟨hi,z,⟨zu,zs⟩,ha,hb,hc,hd,hg,hj,hk,_,_,_,_,_,_,U,hU,_,hsU,_⟩ := he
  obtain ⟨W,hw,hcW,hv,ho,hn⟩ := ht _ zs U hsU hU.1
  have heq := hv.trans hU.1
  have hf (x : XY) (hx : x ∈ closedRegion 2) : W (verticalFlip x) = verticalFlip (W x) := by
    have hx' : verticalFlip x ∈ closedRegion 2 := by simpa [verticalFlip,closedRegion] using hx
    rw [heq hx',heq hx]
    exact z.1.property.1 x hx
  obtain ⟨hm,hu',hf'⟩ := symmetric_baseline (make_baseline hw hcW ho hn) hf
  have ht' := hu'.trans heq
  have hN := newton_of_extension (n:=3) b₆ (by norm_num) (by norm_num) hi z ha _
    hm.smooth hm.compact ht'
  exact ⟨hi,z,zu,ha,hb,hc,hd,hg,hj,hk,_,hm,ht',hN,hf'⟩
end Dust.Spectral
