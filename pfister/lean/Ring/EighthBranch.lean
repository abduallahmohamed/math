import Ring.FirstGain
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

theorem eighth_branch :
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
        AllShift (n:=3) b₆ (by norm_num) ⟨e,he⟩ z ∧
        AllShift (n:=3) b₅ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₅ (by norm_num) z) ∧
        AllShift (n:=3) b₄ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₄ (by norm_num) z) ∧
        ‖diskMul h₆ (radiusShift h₆ (e,z))‖ < 1 ∧
        ‖diskMul h₅ (radiusShift h₅ (e,lowerState h₆ h₅ (by norm_num) z))‖ < 1 ∧
        ‖diskMul h₄ (radiusShift h₄ (e,lowerState h₆ h₄ (by norm_num) z))‖ < 1 ∧
        ∃ U, ExtendedMotion h₆ (vectorValue h₆ (positionPart h₆ z)) U ∧
          MotionOrder 7 U ∧ MotionOrder 8 U := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  filter_upwards [radius_branch u hu] with e he
  obtain ⟨hi,z,zu,ha,hb,hc,hd,hg,hj,hk,sa,sb,sc,ra,rb,rc,U,_,_,hU⟩ := he
  have h5 := extended_lower_eq h₆ h₅ (by norm_num) z U hU
  have h4 := extended_lower_eq h₆ h₄ (by norm_num) z U hU
  have p6 : MotionOrder ((6:ℕ):ℝ) U := ⟨h₆,hU.2.2.2.1.1,hU.2.2.2.2.1⟩
  have f := first_gain (n:=3) (m:=3) b₅ b₄ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨e,hi⟩ (hr:=h₆) (by norm_num) z.1 hU
    (by norm_num at p6 ⊢; exact p6)
  have p7 := f _ _ sb sc h5 h4 hc.1 hk rb rc hg
  have g := first_gain (n:=3) (m:=3) b₆ b₅ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨e,hi⟩ (hr:=h₆) (by norm_num) z.1 hU p7
  have p8 := g _ _ sa sb hU.1 h5 hb.1 hj ra rb hd
  refine ⟨hi,z,zu,ha,hb,hc,hd,hg,hj,hk,sa,sb,sc,ra,rb,rc,U,hU,?_,?_⟩
  · norm_num at p7
    exact p7
  · norm_num at p8
    exact p8
end Dust.Spectral
