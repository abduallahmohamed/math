import Ring.ShapeWitness
noncomputable section
open Dust.Finite Dust.Clock Set
open scoped ContDiff
namespace Dust.Spectral
variable {b : ℝ} {m : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private lemma residual_shape_calculus {E X Y V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E →L[ℝ] Y) (T : V →L[ℝ] Y) (L : E →L[ℝ] X) (C : E →L[ℝ] ℝ)
    (G : X → Y) (S : ℝ × E → V) (u : X) (e : ℝ) (r : Y) (z w : E)
    (hg : DifferentiableAt ℝ G (u + L z)) (hs : DifferentiableAt ℝ S (e,z)) :
    (fderiv ℝ (fun y => (A y - r - T (S (e,y)), C y) +
      ContinuousLinearMap.inl ℝ Y ℝ (G (u + L y))) z w).1 =
      A w - T (fderiv ℝ S (e,z) (0,w)) + fderiv ℝ G (u + L z) (L w) := by
  have hi : HasFDerivAt (fun y : E => (e,y)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hh := T.hasFDerivAt.comp z (hs.hasFDerivAt.comp z hi)
  have hp := ((A.hasFDerivAt.sub_const r).sub hh).prodMk C.hasFDerivAt
  have hq := (ContinuousLinearMap.inl ℝ Y ℝ).hasFDerivAt.comp z
    (hg.hasFDerivAt.comp z (L.hasFDerivAt.const_add u))
  exact congrArg (fun D : E →L[ℝ] Y × ℝ => (D w).1) (hp.add hq).fderiv

theorem residual_shape (bb : 1 < b-1) (hm : b ≤ 2*m) (e : ThinIndex) :
    let hb : 1 < b := by linarith
    let G := physicalGravity bb hm e
    ∀ z w : motionGraph hb × ℝ,
    DifferentiableAt ℝ G (referenceInput bb + changeShape bb (positionPart hb z)) →
    ‖diskMul hb (radiusShift hb (e.val,z))‖ < 1 →
    diskResult hb (fderiv ℝ (thinResidual bb hm e) z w).1 =
      clockTimes hb w.1.val.2 - fderiv ℝ (cubicSpin hb) (e.val,z) (0,w) +
        diskResult hb (fderiv ℝ G (referenceInput bb + changeShape bb (positionPart hb z))
          (changeShape bb (positionPart hb w))) := by
  intro hb G z w hg hs
  exact residual_shape_calculus (accelPart hb) (spinOutput hb)
    ((changeShape bb).comp (positionPart hb)) ((centerMap hb).comp (positionPart hb))
    G (cubicSpin hb) (referenceInput bb) e.val
    (restrictedFlat bb hm (referenceCap bb) (referenceInput bb)) z w hg
    ((smooth_spin_at hb _ hs).differentiableAt (by simp))

end Dust.Spectral
