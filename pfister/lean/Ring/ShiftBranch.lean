import Ring.ShiftPoint
open scoped ContDiff
noncomputable section
open Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096

lemma extended_lower_eq {a r : ℝ} (hr : 1 < r) (ha : 1 < a) (l : a ≤ r)
    (z : motionGraph hr × ℝ) (U : Finite.XY → Finite.XY)
    (hU : ExtendedMotion hr (vectorValue hr (positionPart hr z)) U) :
    EqOn U (vectorValue ha (positionPart ha (lowerState hr ha l z))) (Finite.closedRegion 2) := by
  rw [lower_position]
  intro x hx
  rw [lowerVector_value hr ha l _ hx]
  exact hU.1 hx

theorem lower_shift_jet {a r : ℝ} {n : ℕ} (ha : 1 < a-2) (hn : a ≤ 2*n)
    (hr : 1 < r) (k : ℕ) (hk : a+k ≤ r) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    let l : a ≤ r := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
    ∃ W ∈ 𝓝 (0 : motionGraph hr × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ z ∈ W,
      SmoothRoot b hn ⟨e,he⟩ (lowerState hr h l z) →
      ∀ U, ExtendedMotion hr (vectorValue hr (positionPart hr z)) U →
        ShiftJet b hn ⟨e,he⟩ k U (lowerState hr h l z) := by
  intro h b l
  obtain ⟨W,hW,hw⟩ := shift_jet_near ha hn
  have ht := (lower_tendsto hr h l).eventually (show ∀ᶠ x in 𝓝 _, x ∈ W from hW)
  refine ⟨lowerState hr h l ⁻¹' W,ht,?_⟩
  filter_upwards [hw] with e he
  intro hi z hz hz' U hU
  exact he hi (lowerState hr h l z) hz hz'.1 r hr k hk U hU.2.2.2.1.1
    (extended_lower_eq hr h l z U hU)

theorem shift_branch :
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
        ∃ U, ShiftJet (n:=3) b₅ (by norm_num) ⟨e,he⟩ 1 U (lowerState h₆ h₅ (by norm_num) z) ∧
        ShiftJet (n:=3) b₄ (by norm_num) ⟨e,he⟩ 2 U (lowerState h₆ h₄ (by norm_num) z) ∧
        ExtendedMotion h₆ (vectorValue h₆ (positionPart h₆ z)) U := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  obtain ⟨B,hB,eb⟩ := lower_shift_jet (a:=((5:ℕ):ℝ)) (n:=3) (by norm_num) (by norm_num) h₆ 1 (by norm_num)
  obtain ⟨C,hC,ec⟩ := lower_shift_jet (a:=((4:ℕ):ℝ)) (n:=3) (by norm_num) (by norm_num) h₆ 2 (by norm_num)
  filter_upwards [smooth_branch _ (inter_mem (inter_mem hu hB) hC),eb,ec] with e he fb fc
  obtain ⟨hi,z,⟨⟨zu,zb⟩,zc⟩,ha,hb',hc',U,hU⟩ := he
  exact ⟨hi,z,zu,ha,hb',hc',U,fb hi z zb hb' U hU,fc hi z zc hc' U hU,hU⟩
end Dust.Spectral
