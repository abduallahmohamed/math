import Ring.ActualIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
noncomputable section
open MeasureTheory Dust.Finite
namespace Dust.Spin

def turnD (f : XY → ℝ) (p : XY) := fderiv ℝ f p (-p.2,p.1)

lemma transverse_mean {g : XY → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g)
    (a : XY →L[ℝ] ℝ) (v : XY) (hv : a v = 0) :
    Integrable (fun p => a p * fderiv ℝ g p v) ∧
    (∫ p, a p * fderiv ℝ g p v) = 0 := by
  have hc : Continuous (fun p => fderiv ℝ g p v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun p => a p * fderiv ℝ g p v) :=
    (a.continuous.mul hc).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ v).mul_left (f := fun p => a p))
  have hp : Integrable (fun p => a p * g p) :=
    (a.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hs.mul_left (f := fun p => a p))
  have h0 : Integrable (fun p => fderiv ℝ a p v * g p) := by simp [a.fderiv,hv]
  refine ⟨hi,?_⟩
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h0 hi hp
    (fun p _ => a.differentiableAt) (fun p _ => hg.differentiable one_ne_zero p)]
  simp [a.fderiv,hv]

theorem turnD_mean {g : XY → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    (∫ p, turnD g p) = 0 := by
  obtain ⟨hx,ex⟩ := transverse_mean hg hs (ContinuousLinearMap.fst ℝ ℝ ℝ) (0,1) rfl
  obtain ⟨hz,ez⟩ := transverse_mean hg hs (ContinuousLinearMap.snd ℝ ℝ ℝ) (1,0) rfl
  have he (p : XY) : turnD g p =
      p.1 * fderiv ℝ g p (0,1) - p.2 * fderiv ℝ g p (1,0) := by
    have h : (-p.2,p.1) = p.1 • ((0,1) : XY) - p.2 • ((1,0) : XY) := by ext <;> simp
    rw [turnD,h,map_sub,map_smul,map_smul]
    rfl
  simp_rw [he]
  erw [integral_sub hx hz]
  exact (congrArg₂ (· - ·) ex ez).trans (sub_zero 0)

theorem angular_mean {w f : XY → ℝ} (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w)
    (ht : ∀ p, turnD w p = 0) (hf : ContDiff ℝ 1 f) :
    (∫ p, w p * turnD f p) = 0 := by
  refine Eq.trans ?_ (turnD_mean (hw.mul hf) hs.mul_right)
  apply integral_congr_ae
  filter_upwards with p
  unfold turnD at *
  rw [fderiv_fun_mul (hw.differentiable one_ne_zero p) (hf.differentiable one_ne_zero p)]
  simp [ht p]

theorem angular_integrable {w f : XY → ℝ} (hw : Continuous w) (hs : HasCompactSupport w)
    (hf : ContDiff ℝ 1 f) : Integrable (fun p => w p * turnD f p) := by
  have hc : Continuous (turnD f) :=
    (hf.continuous_fderiv (by simp)).clm_apply (continuous_snd.neg.prodMk continuous_fst)
  exact (hw.mul hc).integrable_of_hasCompactSupport (hs.mul_right (f' := turnD f))

theorem angular_acceleration_mean {w f : XY → ℝ} (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) (ht : ∀ p, turnD w p = 0) (hf : ContDiff ℝ 2 f) :
    (∫ p, w p * turnD (turnD f) p) = 0 := by
  apply angular_mean hw hs ht
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_snd.neg.prodMk contDiff_fst)

end Dust.Spin
#print axioms Dust.Spin.angular_mean
#print axioms Dust.Spin.angular_integrable
#print axioms Dust.Spin.angular_acceleration_mean
