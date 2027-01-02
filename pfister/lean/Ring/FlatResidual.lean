import Ring.ResidualCalculus
noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

def positionPart (h : 1 < a) : (motionGraph h × ℝ) →L[ℝ] DiskVector h :=
  (ContinuousLinearMap.fst ℝ (DiskVector h) (DiskVector h)).comp
    ((motionGraph h).subtypeL.comp (ContinuousLinearMap.fst ℝ (motionGraph h) ℝ))

def accelPart (h : 1 < a) : (motionGraph h × ℝ) →L[ℝ] DiskOutput h :=
  let c : DiskVector h →L[ℝ] DiskOutput h := clockTimes h
  c.comp ((ContinuousLinearMap.snd ℝ (DiskVector h) (DiskVector h)).comp
    ((motionGraph h).subtypeL.comp (ContinuousLinearMap.fst ℝ (motionGraph h) ℝ)))

def spinPart (h : 1 < a) : (motionGraph h × ℝ) →L[ℝ] DiskOutput h :=
  (ContinuousLinearMap.snd ℝ (motionGraph h) ℝ).smulRight
    (show DiskOutput h from horizontal h)

/-- Equation (N) at zero thickness, in displacement coordinates around the
identity. The subtracted reference force is exactly p(x) x. -/
def flatResidual (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    (motionGraph h × ℝ) → (DiskOutput h × ℝ) :=
  let h : 1 < a := by linarith
  let b : 1 < a-1 := by linarith
  let f := restrictedFlat b hn (referenceCap b)
  let u := referenceInput b
  fun z => (accelPart h z + (f (u + changeShape b (positionPart h z)) - f u) - spinPart h z,
    centerMap h (positionPart h z))

lemma flatResidual_zero (ha : 1 < a-2) (hn : a ≤ 2*n) :
    flatResidual ha hn 0 = 0 := by
  let h : 1 < a := by linarith
  let b : 1 < a-1 := by linarith
  exact residual_origin (accelPart h) (spinPart h) ((changeShape b).comp (positionPart h))
    ((centerMap h).comp (positionPart h)) (restrictedFlat b hn (referenceCap b)) (referenceInput b)

theorem flatResidual_deriv (ha : 1 < a-2) (hn : a ≤ 2*n) :
    HasFDerivAt (flatResidual ha hn) (graphOperator ha hn) 0 := by
  let h : 1 < a := by linarith
  let b : 1 < a-1 := by linarith
  exact residual_calculus (accelPart h) (spinPart h) ((changeShape b).comp (positionPart h))
    ((centerMap h).comp (positionPart h)) (restrictedFlat b hn (referenceCap b)) (referenceInput b)
    (reference_agrees b hn).1

end Dust.Spectral
