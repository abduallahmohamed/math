import Ring.FlatResidual
noncomputable section
namespace Dust.Spectral
variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma residual_smooth_at (A T : E →L[ℝ] Y) (L : E →L[ℝ] X) (C : E →L[ℝ] ℝ)
    (f : X → Y) (u : X) (hf : ContDiffAt ℝ 1 f u) :
    ContDiffAt ℝ 1 (fun z => (A z + (f (u + L z) - f u) - T z,C z)) 0 := by
  have hd : ContDiffAt ℝ 1 f (u + L 0) := by rwa [map_zero,add_zero]
  have hl : ContDiffAt ℝ 1 (fun z => u + L z) 0 :=
    contDiffAt_const.add L.contDiff.contDiffAt
  have hg := (hd.comp 0 hl).sub (contDiffAt_const (c := f u))
  exact ((A.contDiff.contDiffAt.add hg).sub T.contDiff.contDiffAt).prodMk C.contDiff.contDiffAt

variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

theorem flatResidual_smooth (ha : 1 < a-2) (hn : a ≤ 2*n) :
    ContDiffAt ℝ 1 (flatResidual ha hn) 0 := by
  let h : 1 < a := by linarith
  let b : 1 < a-1 := by linarith
  exact residual_smooth_at (accelPart h) (spinPart h) ((changeShape b).comp (positionPart h))
    ((centerMap h).comp (positionPart h)) (restrictedFlat b hn (referenceCap b)) (referenceInput b)
    (reference_agrees b hn).1

end Dust.Spectral
#print axioms Dust.Spectral.flatResidual_smooth
