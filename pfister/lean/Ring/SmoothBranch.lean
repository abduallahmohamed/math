import Ring.SmoothResidual
open scoped ContDiff
noncomputable section
open Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

def SmoothRoot {a : ℝ} {n : ℕ} (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex)
    (z : motionGraph (show 1 < a by linarith) × ℝ) : Prop :=
  RegularRoot b hn e z ∧ ContDiffAt ℝ ∞ (thinResidual b hn e) z

/-- One order-six state solves all three equations at a common positive thickness.
All orders use the same auxiliary parametrix index three. -/
theorem smooth_branch :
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
        ∃ U, ExtendedMotion h₆ (vectorValue h₆ (positionPart h₆ z)) U := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  have hn : ((6:ℕ):ℝ) ≤ 2*((3:ℕ):ℝ) := by norm_num
  obtain ⟨v,hv,hv'⟩ := root_lower_near 6 5 (by decide) (by decide) hn
  obtain ⟨w,hw,hw'⟩ := root_lower_near 6 4 (by decide) (by decide) hn
  obtain ⟨A,hA,ea⟩ := smooth_residual (n:=3) b₆ hn
  obtain ⟨B,hB,eb⟩ := smooth_residual (n:=3) b₅ (by norm_num)
  obtain ⟨C,hC,ec⟩ := smooth_residual (n:=3) b₄ (by norm_num)
  have hb := (lower_tendsto h₆ h₅ (by norm_num)).eventually (show ∀ᶠ x in 𝓝 _, x ∈ B from hB)
  have hc := (lower_tendsto h₆ h₄ (by norm_num)).eventually (show ∀ᶠ x in 𝓝 _, x ∈ C from hC)
  have hm := inter_mem (inter_mem (inter_mem (inter_mem (inter_mem hu hv) hw) hA)
    hb) hc
  filter_upwards [extended_branch _ hm,hv',hw',ea,eb,ec] with e he ev ew fa fb fc
  obtain ⟨hi,z,⟨⟨⟨⟨⟨zu,zv⟩,zw⟩,za⟩,zb⟩,zc⟩,hr,hU⟩ := he
  exact ⟨hi,z,zu,⟨hr,fa hi z za⟩,⟨ev hi z zv hr.1,fb hi _ zb⟩,
    ⟨ew hi z zw hr.1,fc hi _ zc⟩,hU⟩
end Dust.Spectral
