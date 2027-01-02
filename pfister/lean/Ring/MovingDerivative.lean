import Ring.MovingFrame
import Ring.ProjectedAcceleration
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

def pathVector (δ ε : ℝ) (W : XY → XY) (f : Dust.Fields) (a : XY) : Vec :=
  RelMotion.velocity δ (radiusAt ε W a) (fieldRate δ ε W f a) (sectionVelocity W a)

lemma tube_origin (ε : ℝ) (W : XY → XY) (a : XY) :
    tubeMap ε W (originAngle a) = atMeridian ε W a := by
  ext i
  fin_cases i <;> simp [tubeMap,originAngle,cylinder,atMeridian,radiusAt]

lemma tube_tangent (hw : BaselineChart W) (δ : ℝ) (he : 0 < ε) (f : Dust.Fields) (a : XY) :
    fderiv ℝ (tubeMap ε W) (originAngle a) (lapVector δ ε (fieldRate δ ε W f) a) =
      spacePart (pathVector δ ε W f a) := by
  have h := tubeMap_lap hw δ he (fieldRate δ ε W f) (originAngle a)
  refine h.trans ?_
  ext i
  fin_cases i <;> simp [originAngle,spin,rotation,xy,localFlow,spacePart,pathVector,RelMotion.velocity]

variable (h : ChartFields δ ε t W (sectionVelocity W) H f)
  (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
include h hd he hw

theorem ChartFields.path_vector {a : XY} (ha : rad a ≤ 1) :
    f.u (atMeridian ε W a) = f.u (atMeridian ε W a) 0 • pathVector δ ε W f a := by
  unfold pathVector
  rw [h.rate_eq hd he hw ha,h.velocity _ ha]
  simp [fourVelocity,RelMotion.velocity]

theorem ChartFields.moving_velocity (hs : AxialFields f) {p : Space}
    (ha : rad (planePart p) < 1) (i : Fin 3) :
    f.u (tubeMap ε W p) i.succ / f.u (tubeMap ε W p) 0 =
      movingFrame δ ε W (fieldRate δ ε W f) p i := by
  let a := planePart p
  have hb : atMeridian ε W a ∈ f.support :=
    subset_closure (show atMeridian ε W a ∈ {x | 0 < f.rho x} from h.base_occupied ha)
  rw [base_spin,show (p 0,p 1) = a from rfl,hs.flow _ _ hb]
  change _ / (f.u (atMeridian ε W a) 0) = _
  rw [div_eq_iff (h.future_base ha.le).ne']
  conv_lhs => rw [h.path_vector hd he hw (a:=a) ha.le]
  fin_cases i <;> simp [liftSpin,spacePart,spin,rotation,xy,pathVector,RelMotion.velocity,
    movingFrame,localFlow,a,planePart] <;> ring

theorem ChartFields.moving_deriv (hc : CurrentRegular f) (hs : AxialFields f) {a : XY}
    (ha : rad a < 1) (i : Fin 3) :
    fderiv ℝ (fun y => f.u y i.succ / f.u y 0) (atMeridian ε W a)
      (spacePart (pathVector δ ε W f a)) =
    fderiv ℝ (fun q => movingFrame δ ε W (fieldRate δ ε W f) q i) (originAngle a)
      (lapVector δ ε (fieldRate δ ε W f) a) := by
  let q := fun y => f.u y i.succ / f.u y 0
  let p := originAngle a
  have hu (j : Index) := (hc.velocity j).differentiable (by simp) (atMeridian ε W a)
  have hq : DifferentiableAt ℝ q (tubeMap ε W p) := by
    rw [show p = originAngle a from rfl,tube_origin]
    unfold q
    simp only [div_eq_mul_inv]
    exact (hu _).mul ((hu 0).inv (h.future_base ha.le).ne')
  have hm : q ∘ tubeMap ε W =ᶠ[𝓝 p] fun y => movingFrame δ ε W (fieldRate δ ε W f) y i := by
    have hr : rad (planePart p) < 1 := ha
    filter_upwards [(rad_cont.comp planePart.continuous).continuousAt.eventually
      (gt_mem_nhds hr)] with y hy
    exact h.moving_velocity hd he hw hs hy i
  have hh := hm.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp p hq ((tubeMap_smooth hw ε).differentiable (by simp) p)] at hh
  rw [← hh,ContinuousLinearMap.comp_apply]
  unfold p
  rw [tube_tangent hw δ he.1,tube_origin]
end Dust.Spectral
