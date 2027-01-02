import Ring.CoordinateBranch
import Ring.MirrorNewtonRoot
open scoped ContDiff
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

def SimpleMirror {a : ℝ} {n : ℕ} (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex)
    (z : motionGraph (show 1 < a by linarith) × ℝ) : Prop :=
  let h : 1 < a := by linarith
  thinResidual b hn e =ᶠ[𝓝 z] mirrorIn h ∘ mirrorNewton b hn e ∧
  mirrorNewton b hn e z = 0 ∧ (fderiv ℝ (mirrorNewton b hn e) z).IsInvertible

theorem mirror_branch :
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
          NewtonSmooth e z.2 W ∧ ∀ x, W (verticalFlip x) = verticalFlip (W x) := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  obtain ⟨t,ht,at₆⟩ := mirror_newton_near (n:=3) b₆ (by norm_num)
  obtain ⟨v,hv,at₅⟩ := mirror_newton_near (n:=3) b₅ (by norm_num)
  obtain ⟨w,hw,at₄⟩ := mirror_newton_near (n:=3) b₄ (by norm_num)
  have h₅' := (lower_tendsto h₆ h₅ (by norm_num)).eventually (eventually_mem_set.mpr hv)
  have h₄' := (lower_tendsto h₆ h₄ (by norm_num)).eventually (eventually_mem_set.mpr hw)
  filter_upwards [coordinate_branch _ (inter_mem hu (inter_mem ht (inter_mem h₅' h₄'))),
    at₆,at₅,at₄] with e h p q r
  obtain ⟨he,z,⟨zu,zt,zv,zw⟩,a,b,c,d⟩ := h
  exact ⟨he,z,zu,a,b,c,p he z zt a,q he _ zv b,r he _ zw c,d⟩

end Dust.Spectral
