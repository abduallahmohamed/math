import Ring.GravityBranch
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

def AllShift {a : ℝ} {n : ℕ} (b : 1 < a-1) (hn : a ≤ 2*n)
    (e : ThinIndex) (z : motionGraph (show 1 < a by linarith) × ℝ) : Prop :=
  ∀ (r : ℝ) (hr : 1 < r) (k : ℕ), a+k ≤ r →
    ∀ U, PlanePair hr U → EqOn U (vectorValue (show 1 < a by linarith) (positionPart (show 1 < a by linarith) z))
      (closedRegion 2) → ShiftJet b hn e k U z

theorem all_shift_branch :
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
        ∃ U, ShiftJet (n:=3) b₅ (by norm_num) ⟨e,he⟩ 1 U (lowerState h₆ h₅ (by norm_num) z) ∧
        ShiftJet (n:=3) b₄ (by norm_num) ⟨e,he⟩ 2 U (lowerState h₆ h₄ (by norm_num) z) ∧
        ExtendedMotion h₆ (vectorValue h₆ (positionPart h₆ z)) U := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  obtain ⟨A,hA,ea⟩ := shift_jet_near (a:=((6:ℕ):ℝ)) (n:=3) (by norm_num) (by norm_num)
  obtain ⟨B,hB,eb⟩ := shift_jet_near (a:=((5:ℕ):ℝ)) (n:=3) (by norm_num) (by norm_num)
  obtain ⟨C,hC,ec⟩ := shift_jet_near (a:=((4:ℕ):ℝ)) (n:=3) (by norm_num) (by norm_num)
  have hs := (lower_tendsto h₆ h₅ (by norm_num)).eventually (show ∀ᶠ x in 𝓝 _, x ∈ B from hB)
  have ht := (lower_tendsto h₆ h₄ (by norm_num)).eventually (show ∀ᶠ x in 𝓝 _, x ∈ C from hC)
  filter_upwards [gravity_branch _ (inter_mem (inter_mem hu hA) (inter_mem hs ht)),ea,eb,ec]
    with e he fa fb fc
  obtain ⟨hi,z,⟨⟨zu,za⟩,zb,zc⟩,ha,hb,hc,hd,hg,hj,hk,hU⟩ := he
  have hb' := fb hi (lowerState h₆ h₅ (by norm_num) z)
  have hc' := fc hi (lowerState h₆ h₄ (by norm_num) z)
  exact ⟨hi,z,zu,ha,hb,hc,hd,hg,hj,hk,fa hi z za ha.1,hb' zb hb.1,hc' zc hc.1,hU⟩
end Dust.Spectral
