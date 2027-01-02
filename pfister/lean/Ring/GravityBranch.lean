import Ring.GravityWitness
noncomputable section
open Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

lemma compatible_state_near {a b : ℝ} {n m : ℕ}
    (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) :
    let ha : 1 < a := by linarith
    ∃ W ∈ 𝓝 (0 : motionGraph ha × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ hi : e ∈ Ioc (0:ℝ) (1/24), ∀ z ∈ W,
        CompatibleGravity ba bb h hn hm ⟨e,hi⟩ (referenceInput ba + changeShape ba (positionPart ha z)) := by
  intro ha
  obtain ⟨W,hW,hc⟩ := compatible_gravity_near ba bb h hn hm
  let L := (changeShape ba).comp (positionPart ha)
  let T := fun z => referenceInput ba + L z
  have ht : Continuous T := continuous_const.add L.continuous
  have h0 : T 0 = referenceInput ba := by simp [T]
  refine ⟨T ⁻¹' W, ht.continuousAt.preimage_mem_nhds (by rw [h0]; exact hW),?_⟩
  filter_upwards [hc] with e he
  exact fun hi z hz => he hi (T z) hz

theorem gravity_branch :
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
        ∃ U, ShiftJet (n:=3) b₅ (by norm_num) ⟨e,he⟩ 1 U (lowerState h₆ h₅ (by norm_num) z) ∧
        ShiftJet (n:=3) b₄ (by norm_num) ⟨e,he⟩ 2 U (lowerState h₆ h₄ (by norm_num) z) ∧
        ExtendedMotion h₆ (vectorValue h₆ (positionPart h₆ z)) U := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  obtain ⟨s,hs,es⟩ := compatible_state_near (n:=3) (m:=3) b₆ b₅ (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t,ht,et⟩ := compatible_state_near (n:=3) (m:=3) b₅ b₄ (by norm_num) (by norm_num) (by norm_num)
  have ht' := (lower_tendsto h₆ h₅ (by norm_num)).eventually (show ∀ᶠ x in 𝓝 _, x ∈ t from ht)
  filter_upwards [gain_branch _ (inter_mem (inter_mem hu hs) ht'),es,et] with e he fs ft
  obtain ⟨hi,z,⟨⟨zu,zs⟩,zt⟩,ha,hb,hc,hd,hg,hU⟩ := he
  have hj := ft hi (lowerState h₆ h₅ (by norm_num) z)
  exact ⟨hi,z,zu,ha,hb,hc,hd,hg,fs hi z zs,hj zt,hU⟩
end Dust.Spectral
