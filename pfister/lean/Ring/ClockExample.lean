import Ring.CoreProfile
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Real Set
open scoped ContDiff
namespace Dust.Clock

/-- The transition argument falls from one at radius 1/3 to zero at radius one. -/
def smoothWeight (r : ℝ) : ℝ := smoothTransition (3*(1-r)/2)

theorem smoothWeight_contDiff : ContDiff ℝ ∞ smoothWeight :=
  smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun r : ℝ => 3*(1-r)/2) by fun_prop)

theorem smoothWeight_profile : Profile smoothWeight where
  cont := smoothWeight_contDiff.continuous
  mono := by
    intro r _ s _ h
    exact smoothTransition.monotone (by linarith : 3*(1-s)/2 ≤ 3*(1-r)/2)
  core := by
    intro r hr
    unfold smoothWeight
    rw [smoothTransition.one_of_one_le (by linarith [hr.2] : 1 ≤ 3*(1-r)/2),
      smoothTransition.one_of_one_le (by norm_num)]
  pos := fun r hr => smoothTransition.pos_of_pos (by linarith [hr.2] : 0 < 3*(1-r)/2)
  vacuum := fun r hr => smoothTransition.zero_of_nonpos (by linarith : 3*(1-r)/2 ≤ 0)

theorem Profile.scale {w : ℝ → ℝ} (hw : Profile w) {c : ℝ} (hc : 0 < c) :
    Profile (fun r => c * w r) where
  cont := continuous_const.mul hw.cont
  mono := fun _ ha _ hb h => mul_le_mul_of_nonneg_left (hw.mono ha hb h) hc.le
  core := fun r hr => congrArg (c * ·) (hw.core r hr)
  pos := fun r hr => mul_pos hc (hw.pos r hr)
  vacuum := fun r hr => by rw [hw.vacuum r hr,mul_zero]

theorem mass_scale (w : ℝ → ℝ) (c r : ℝ) :
    mass (fun s => c * w s) r = c * mass w r := by
  simp only [mass, mul_assoc, intervalIntegral.integral_const_mul]
  ring

def normalizedWeight (r : ℝ) : ℝ := (mass smoothWeight 1)⁻¹ * smoothWeight r

theorem normalizedWeight_spec :
    Profile normalizedWeight ∧ ContDiff ℝ ∞ normalizedWeight ∧ mass normalizedWeight 1 = 1 := by
  have h := smoothWeight_profile.mass_pos zero_lt_one
  refine ⟨smoothWeight_profile.scale (inv_pos.mpr h), contDiff_const.mul smoothWeight_contDiff, ?_⟩
  unfold normalizedWeight
  rw [mass_scale, inv_mul_cancel₀ h.ne']

end Dust.Clock
#print axioms Dust.Clock.smoothWeight_profile
#print axioms Dust.Clock.smoothWeight_contDiff
#print axioms Dust.Clock.normalizedWeight_spec
