import Ring.SectionAcceleration
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

def originAngle (a : XY) : Space := ![a.1,a.2,0]
def planePart : Space →L[ℝ] XY := (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

def movingFrame (δ ε : ℝ) (W : XY → XY) (b : XY → ℝ) (p : Space) :=
  spin (p 2) (localFlow δ (radiusAt ε W (planePart p)) (b (planePart p))
    (sectionVelocity W (planePart p)))

theorem frame_deriv (hw : BaselineChart W) (δ ε : ℝ) {b : XY → ℝ} {a : XY}
    (hb : DifferentiableAt ℝ b a) (v : Space) :
    let p := originAngle a
    let d := fderiv ℝ (sectionVelocity W) a (planePart v)
    fderiv ℝ (fun q => movingFrame δ ε W b q 0) p v =
      δ * d.1 - v 2 * (δ * radiusAt ε W a * b a) ∧
    fderiv ℝ (fun q => movingFrame δ ε W b q 2) p v = δ * d.2 := by
  intro p d
  let Q : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have ht := Q.hasFDerivAt (x:=p)
  have hx := ((hw.small.forward.differentiable one_ne_zero (planePart p)).hasFDerivAt.comp p
    planePart.hasFDerivAt)
  have hv := (((sectionVelocity_smooth hw.smooth).differentiable (by simp) (planePart p)).hasFDerivAt.comp
    p planePart.hasFDerivAt)
  have hr := (hx.fst.const_mul ε).const_add 1
  have ha := (show DifferentiableAt ℝ b (planePart p) from hb).hasFDerivAt.comp p planePart.hasFDerivAt
  have h0 := (ht.cos.mul (hv.fst.const_mul δ)).sub (ht.sin.mul ((hr.const_mul δ).mul ha))
  have h2 := hv.snd.const_mul δ
  constructor
  · refine (DFunLike.congr_fun h0.fderiv v).trans ?_
    simp [Q,p,originAngle,d,radiusAt,planePart]
    ring
  · exact DFunLike.congr_fun h2.fderiv v

theorem frame_lap (hw : BaselineChart W) (δ ε : ℝ) {b : XY → ℝ} {a : XY}
    (hb : DifferentiableAt ℝ b a) :
    let p := originAngle a
    let d := speedSq a • turnAccel (deform W) a
    let v := lapVector δ ε b a
    fderiv ℝ (fun q => movingFrame δ ε W b q 0) p v =
      δ^2 / ε * d.1 - radiusAt ε W a * (δ * b a)^2 ∧
    fderiv ℝ (fun q => movingFrame δ ε W b q 2) p v = δ^2 / ε * d.2 := by
  intro p d v
  have hv : planePart v = (δ * √(speedSq a) / ε) • (-a.2,a.1) := rfl
  have hd : fderiv ℝ (sectionVelocity W) a (planePart v) = (δ/ε) • d := by
    rw [hv,map_smul,show d = _ from (section_acceleration hw a).symm,smul_smul]
    congr 1
    ring
  obtain ⟨h1,h3⟩ := frame_deriv hw δ ε hb v
  rw [h1,h3,hd]
  have hz : v 2 = δ * b a := rfl
  rw [hz]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> ring
end Dust.Spectral
