import Ring.ChartStar

noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Real
open scoped ContDiff
namespace Dust.Spectral

private lemma turn_pair {X : XY → XY} (hx : ContDiff ℝ ∞ X) (a : XY) :
    fderiv ℝ X a (-a.2,a.1) =
      (turnD (fun y => (X y).1) a,turnD (fun y => (X y).2) a) := by
  have hd := (hx.differentiable (by simp) a).hasFDerivAt
  unfold turnD
  rw [hd.fst.fderiv,hd.snd.fderiv]
  rfl

theorem section_acceleration {W : XY → XY} (hw : BaselineChart W) (a : XY) :
    Real.sqrt (speedSq a) • fderiv ℝ (sectionVelocity W) a (-a.2,a.1) =
      speedSq a • turnAccel (deform W) a := by
  let g := fun x => Real.sqrt (speedSq x)
  let Z := fun x : XY => fderiv ℝ (deform W) x (-x.2,x.1)
  have hg : ContDiff ℝ 1 g :=
    (speed_smooth.of_le (by simp)).sqrt (fun x => (clock_positive x).ne')
  have h0 : fderiv ℝ g a (-a.2,a.1) = 0 :=
    radial_turn (v:=fun r => √(Dust.Clock.p normalizedWeight r)) hg a
  have hx : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw.smooth
  have hz : ContDiff ℝ ∞ Z :=
    (hx.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_snd.neg.prodMk contDiff_fst)
  have ht : fderiv ℝ Z a (-a.2,a.1) = turnAccel (deform W) a := by
    rw [turn_pair hz]
    simp only [Z,turn_pair hx,turnAccel]
  change g a • fderiv ℝ (fun x => g x • Z x) a (-a.2,a.1) = _
  rw [fderiv_fun_smul (hg.differentiable one_ne_zero a) (hz.differentiable (by simp) a)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ht,h0,zero_smul,add_zero,smul_smul]
  rw [show g a * g a = speedSq a from Real.mul_self_sqrt (clock_positive a).le]

end Dust.Spectral
