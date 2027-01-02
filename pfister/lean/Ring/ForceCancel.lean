import Ring.MovingDerivative
import Ring.FreeFallRank
import Ring.AccelerationPair
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}


def MotionResidual (δ ε : ℝ) (W : XY → XY) (f : Dust.Fields) (U : Metric) (a : XY) :=
  speedSq a • turnAccel (deform W) a +
    RelMotion.force U (f.gi (atMeridian ε W a)) (atMeridian ε W a) ε δ
      (radiusAt ε W a) (fieldRate δ ε W f a) (sectionVelocity W a)

lemma force_cancel {δ ε R b s d g : ℝ} (he : 0 < ε)
    (h : d + ε / δ^2 * (g - R * (δ*b)^2) = 0) (hd : 0 < δ) :
    s^2 * (δ^2 / ε * d - R * (δ*b)^2 + g) = 0 := by
  field_simp at h
  apply mul_eq_zero_of_right
  field_simp
  linarith

variable {U : Metric}
variable (h : ChartFields δ ε t W (sectionVelocity W) H f)
  (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
  (hc : CurrentRegular f) (hs : AxialFields f)
  (hg : ∀ y i j, f.g y i j = RelMotion.flat i j + δ^2 * U y i j)
  (hu : ∀ i j, Differentiable ℝ (fun y => U y i j))
include h hd he hw hc hs hg hu

theorem ChartFields.projected_fall {a : XY} (ha : rad a < 1)
    (hm : MotionResidual δ ε W f U a = 0) :
    let x := atMeridian ε W a
    let v := pathVector δ ε W f a
    f.acceleration 1 x - v 1 * f.acceleration 0 x = 0 ∧
    f.acceleration 3 x - v 3 * f.acceleration 0 x = 0 := by
  intro x v
  have hv := h.path_vector hd he hw ha.le
  have hp := h.future_base ha.le
  have hdv (i : Fin 3) := h.moving_deriv hd he hw hc hs ha i
  obtain ⟨h1,h3⟩ := frame_lap hw δ ε (h.rate_diff hd he hw hc ha.le)
  unfold MotionResidual at hm
  rw [force_physical f U _ _ _ _ _ hd.ne' hg (fun i j => hu i j _)] at hm
  have hm1 := congrArg Prod.fst hm
  have hm3 := congrArg Prod.snd hm
  simp only [Prod.fst_add,Prod.fst_zero] at hm1
  constructor
  · rw [projected_accel hc hv hp]
    have hr := (hdv 0).trans h1
    change fderiv ℝ (fun y => f.u y 1 / f.u y 0) x (spacePart v) = _ at hr
    rw [hr]
    exact force_cancel he.1 hm1 hd
  · rw [projected_accel hc hv hp]
    have hr := (hdv 2).trans h3
    change fderiv ℝ (fun y => f.u y 3 / f.u y 0) x (spacePart v) = _ at hr
    rw [hr]
    apply mul_eq_zero_of_right
    change (speedSq a • turnAccel (deform W) a).2 + ε / δ^2 *
      RelMotion.project (fun i j k => f.Γ i j k x) v 3 = 0 at hm3
    have := he.1
    field_simp at hm3 ⊢
    linarith
end Dust.Spectral
