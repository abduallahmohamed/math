import Ring.AverageStep
import Ring.AverageEval
import Ring.AverageWindow
import Ring.TraceLift
import Ring.DiskSpace
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

theorem average_lift (hs : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (χ : AvgCut)
    (β : FullCut) :
    ∃ T : Coeff →L[ℝ] Spectral.Coeff, ∀ a,
      Represents (show 1 < s by linarith) (T a) (fiberAvg ε Y χ (β.val * scalar hs a)) := by
  let ht : 1 < s := by linarith
  have hbound : AverageBound ε Y s s χ := by
    obtain ⟨n,rfl⟩ := hn
    exact avg_bound he hy n χ
  obtain ⟨C,hc,hb⟩ := hbound
  obtain ⟨D,hD⟩ := cut_mul_exists hs β.smooth β.compact
  let K := D.comp realCoeff
  have hK (a : Coeff) : scalar hs (K a) = β.val * scalar hs a := by
    funext p
    simp only [scalar,K,ContinuousLinearMap.comp_apply,hD,realCoeff_apply,
      ← Complex.ofReal_mul,Complex.ofReal_re,Pi.mul_apply]
  choose L hL using avg_eval hs ε hy χ
  let A : Coeff →L[ℝ] (Plane → ℂ) := ContinuousLinearMap.pi fun p =>
    Complex.ofRealCLM.comp ((L (Finite.xy p)).comp K)
  let B : Spectral.Coeff →L[ℝ] (Plane → ℂ) := ContinuousLinearMap.pi fun p =>
    (BoundedContinuousFunction.evalCLM ℝ p).comp (Spectral.sobolevEmbed ht)
  have hi : Function.Injective B := by
    intro a b h
    apply Spectral.sobolevEmbed_injective ht
    exact BoundedContinuousFunction.ext fun p => congrFun h p
  have hAB (a : Coeff) (b : Spectral.Coeff) :
      B b = A a ↔ Represents ht b (fiberAvg ε Y χ (β.val * scalar hs a)) := by
    rw [funext_iff]
    apply forall_congr'
    intro p
    change Spectral.sobolevEmbed ht b p = (L (Finite.xy p) (K a) : ℂ) ↔ _
    rw [hL,hK]
  have hl (a : Coeff) (ha : a ∈ traceCore hs) :
      ∃ b, B b = A a ∧ ‖b‖ ≤ C * ‖K‖ * ‖a‖ := by
    let f := β.val * scalar hs a
    have hf : ContDiff ℝ ∞ f := β.smooth.mul ha
    have hrep : LocalRep s (K a) f := by
      apply rep_embed hs
      intro p
      rw [ContinuousLinearMap.comp_apply,hD,realCoeff_apply,← Complex.ofReal_mul]
      rfl
    obtain ⟨b,hr,hb'⟩ := hb _ _ hrep hf β.compact.mul_right
    refine ⟨b,(hAB a b).mpr (plane_rep_value hr ht (avg_smooth ε hy χ hf).1.continuous),hb'.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (K.le_opNorm _) hc
  obtain ⟨T,hT⟩ := bounded_lift_dense A B hi (traceCore hs) (traceCore_dense hs)
    (C * ‖K‖) (by positivity) hl
  exact ⟨T,fun a => (hAB _ _).mp (hT a)⟩

end Dust.Spectral.Spatial
