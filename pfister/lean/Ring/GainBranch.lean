import Ring.LowerGain
noncomputable section
open Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 270000
set_option synthInstance.maxSize 4096

theorem lowerState_trans {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (h : b ≤ a) (g : c ≤ b) (z : motionGraph ha × ℝ) :
    lowerState hb hc g (lowerState ha hb h z) = lowerState ha hc (g.trans h) z := by
  have hv (v : DiskVector ha) :
      lowerVector hb hc g (lowerVector ha hb h v) = lowerVector ha hc (g.trans h) v :=
    Prod.ext (lowerDisk_trans ha hb hc h g v.1) (lowerDisk_trans ha hb hc h g v.2)
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
  · change positionPart hc (lowerState hb hc g (lowerState ha hb h z)) =
      positionPart hc (lowerState ha hc (g.trans h) z)
    rw [lower_position,lower_position,lower_position,hv]
  · rw [lower_accel,lower_accel,lower_accel,hv]
  · rw [lower_t,lower_t,lower_t]

theorem gain_branch :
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
        ∃ U, ShiftJet (n:=3) b₅ (by norm_num) ⟨e,he⟩ 1 U (lowerState h₆ h₅ (by norm_num) z) ∧
        ShiftJet (n:=3) b₄ (by norm_num) ⟨e,he⟩ 2 U (lowerState h₆ h₄ (by norm_num) z) ∧
        ExtendedMotion h₆ (vectorValue h₆ (positionPart h₆ z)) U := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  obtain ⟨s,hs,es⟩ := gain_near (n:=3) (m:=3) b₆ b₅ (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t,ht,et⟩ := gain_near (n:=3) (m:=3) b₅ b₄ (by norm_num) (by norm_num) (by norm_num)
  have ht' := (lower_tendsto h₆ h₅ (by norm_num)).eventually (show ∀ᶠ x in 𝓝 _, x ∈ t from ht)
  filter_upwards [shift_branch _ (inter_mem (inter_mem hu hs) ht'),es,et] with e he fs ft
  obtain ⟨hi,z,⟨⟨zu,zs⟩,zt⟩,ha,hb,hc,hU⟩ := he
  have hgg := ft hi (lowerState h₆ h₅ (by norm_num) z)
  have hgf := hgg zt
  have hg := hgf hb
  rw [lowerState_trans] at hg
  exact ⟨hi,z,zu,ha,hb,hc,fs hi z zs ha hb,hg hc,hU⟩
end Dust.Spectral
