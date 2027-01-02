import Ring.TurnStep
import Ring.TurnDense
import Ring.AverageDisk
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}


theorem turn_lift (hs : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (χ : TraceCut) :
    let ht : 1 < s := by linarith
    ∃ T : Spectral.Coeff →L[ℝ] Coeff, ∀ a (p : Domain),
      sobolevEmbed hs (T a) p = (↑(χ.val p.ofLp *
        (diskCutoff * turnScalar ht a) (tubeLabel ε Y p.ofLp)) : ℂ) := by
  intro ht
  have hbound : TurnBound ε Y s s χ := by
    obtain ⟨n,rfl⟩ := hn
    exact turn_bound he hy n χ
  obtain ⟨C,hc,hb⟩ := hbound
  obtain ⟨K,hK⟩ := turn_cut_mul ht diskCutoff_smooth diskCutoff_compact
  let A : Spectral.Coeff →L[ℝ] (Domain → ℂ) := ContinuousLinearMap.pi fun p =>
    let z := tubeLabel ε Y p.ofLp
    Complex.ofRealCLM.comp (χ.val p.ofLp • (diskCutoff z • realAt ht (Finite.xy.symm z)))
  let B : Coeff →L[ℝ] (Domain → ℂ) := ContinuousLinearMap.pi fun p =>
    (BoundedContinuousFunction.evalCLM ℝ p).comp (sobolevEmbed hs)
  have hi : Function.Injective B := by
    intro a b h
    apply sobolevEmbed_injective hs
    exact BoundedContinuousFunction.ext fun p => congrFun h p
  have hl (a : Spectral.Coeff) (ha : a ∈ turnCore ht) :
      ∃ b, B b = A a ∧ ‖b‖ ≤ C * ‖K‖ * ‖a‖ := by
    have hf : ContDiff ℝ ∞ (diskCutoff * turnScalar ht a) := diskCutoff_smooth.mul ha
    obtain ⟨b,hr,nb⟩ := hb _ _ (hK a) hf diskCutoff_compact.mul_right
    refine ⟨b,funext (rep_value hr hs (turn_smooth he hy χ hf).1.continuous),nb.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (K.le_opNorm _) hc
  obtain ⟨T,hT⟩ := bounded_lift_dense A B hi (turnCore ht) (turnCore_dense ht)
    (C * ‖K‖) (by positivity) hl
  exact ⟨T,fun a p => congrFun (hT a) p⟩

end Dust.Spectral.Spatial
