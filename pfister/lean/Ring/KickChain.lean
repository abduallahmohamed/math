import Ring.OrbitKick
noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096
variable {δ ε t r : ℝ} {W : XY → XY} {U : Metric} {p : XY}

theorem orbitInput_eq (hw : ContDiff ℝ 2 W) (r s : ℝ) :
    orbitInput r W (turnXY s (r,0)) = fullState W r s := by
  let p := turnXY s (r,0)
  have hx : ContDiff ℝ 2 (deform W) := contDiff_id.add hw
  have dx := (hx.differentiable (by norm_num) p).hasFDerivAt
  have hv : velocity (deform W) p = fderiv ℝ (deform W) p (-p.2,p.1) := by
    unfold velocity turnD
    rw [dx.fst.fderiv,dx.snd.fderiv]
    rfl
  have hp : speedSq p = speedSq (r,0) := by rw [speedSq,rad_turnXY]; rfl
  refine Prod.ext rfl ?_
  change (√(speedSq (r,0)))⁻¹ • sectionVelocity W p = velocity (deform W) p
  rw [sectionVelocity,hp,hv,inv_smul_smul₀ (sqrt_pos.mpr (clock_positive _)).ne']

theorem kick_zero (he : 0 < ε) (hr : 0 < radiusAt ε W p) (ht : 0 < t)
    (U : Metric) (v : XY) :
    kickForce 0 ε t W U v p = kickForce 0 ε t W U 0 p := by
  unfold kickForce
  dsimp only [trialMetric]
  rw [RelMotion.perturbed_zero,flat_inverse,(RelMotion.clock_initial hr _ _ _).2.2.1,
    (RelMotion.clock_initial hr _ _ _).2.2.1,RelMotion.force_zero _ _ _ he hr ht.le,
    RelMotion.force_zero _ _ _ he hr ht.le]

theorem kick_derivative (hf : DifferentiableAt ℝ (orbitField δ ε t U r) (orbitInput r W p)) :
    let F := orbitField δ ε t U r
    let D := (ContinuousLinearMap.snd ℝ XY XY).comp (fderiv ℝ F (orbitInput r W p))
    D.comp (ContinuousLinearMap.inr ℝ XY XY) =
      (-(speedSq (r,0))⁻¹ * √(speedSq (r,0))) •
        fderiv ℝ (fun v => kickForce δ ε t W U v p) 0 := by
  intro F D
  let a := √(speedSq (r,0))
  let c := -(speedSq (r,0))⁻¹
  have ha : a ≠ 0 := (sqrt_pos.mpr (clock_positive _)).ne'
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (clock_positive _).ne')
  let z := orbitInput r W p
  let I := ContinuousLinearMap.inr ℝ XY XY
  let B : XY →L[ℝ] OrbitState := a⁻¹ • I
  let g := fun v => z + B v
  have hg : HasFDerivAt g B 0 := B.hasFDerivAt.const_add z
  have hF : HasFDerivAt F (fderiv ℝ F z) (g 0) := by
    rw [show g 0 = z by simp [g]]
    exact hf.hasFDerivAt
  have hfg : HasFDerivAt (fun v => (F (g v)).2) (D.comp B) 0 :=
    (hF.comp 0 hg).snd
  have heq : (fun v => c⁻¹ • (F (g v)).2) = (fun v => kickForce δ ε t W U v p) := by
    funext v
    have hv : a • (g v).2 = sectionVelocity W p + v := by
      change a • (a⁻¹ • sectionVelocity W p + a⁻¹ • v) = _
      rw [smul_add,smul_inv_smul₀ ha,smul_inv_smul₀ ha]
    have hx : (F (g v)).2 = c • kickForce δ ε t W U v p := by
      unfold F orbitField kickForce
      dsimp only
      have hp : (g v).1 = deform W p := by
        change deform W p + a⁻¹ • (0 : XY) = _
        rw [smul_zero,add_zero]
      rw [hv,hp]
      rfl
    rw [hx,inv_smul_smul₀ hc]
  have hk : HasFDerivAt (fun v => c⁻¹ • (F (g v)).2) (c⁻¹ • D.comp B) 0 :=
    hfg.const_smul c⁻¹
  rw [heq] at hk
  rw [hk.fderiv]
  change D.comp I = (c * a) • c⁻¹ • D.comp B
  apply ContinuousLinearMap.ext
  intro v
  simp only [B,smul_apply,ContinuousLinearMap.comp_apply,map_smul,smul_smul]
  rw [show c * a * c⁻¹ * a⁻¹ = 1 by field_simp,one_smul]

end Dust.Spectral
