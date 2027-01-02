import Ring.RegularMotion
import Ring.GaugeBridge
import Ring.FarCoefficient
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

variable {U : Metric}

def MotionLaw (δ ε t : ℝ) (W : XY → XY) (U : Metric) :=
  ∀ a, rad a < 1 → regularMotion δ ε t W U a = 0

def ReducedLaw (F : Dust.Fields) :=
  ∀ x i j, F.reducedRic i j x = 8 * π * F.traceReverse F.stress i j x

variable (d : TrialData δ ε t W U) (hm : MotionLaw δ ε t W U)
include d hm

theorem TrialData.stress :
    let F := candidate δ ε t W U
    ∀ x b, F.divUpper F.stress b x = 0 := by
  intro F x b
  exact F.stress_conserved x (d.regular.density.differentiable (by simp) x)
    (fun i => (d.regular.velocity i).differentiable (by simp) x)
    (d.conservation x) (d.geodesic hm x) (d.matching.spatial.sign x) b

theorem TrialData.gauge_divergence (hr : ReducedLaw (candidate δ ε t W U)) :
    let F := candidate δ ε t W U
    (∀ x b, F.divUpper (F.traceLift F.ric) b x = 0) →
    (∀ a b, Differentiable ℝ (F.traceLift F.gaugeCorrection a b)) →
    ∀ x b, F.divUpper (F.traceLift F.gaugeCorrection) b x = 0 := by
  intro F hb hg
  exact F.gauge_divergence_of_dust d.regular.inverse hr hb hg
    (d.regular.density.differentiable (by simp))
    (fun i => (d.regular.velocity i).differentiable (by simp))
    d.conservation (d.geodesic hm) d.matching.spatial.sign

theorem TrialData.star (hr : ReducedLaw (candidate δ ε t W U))
    (hz : (candidate δ ε t W U).contracted = 0) (ho : (candidate δ ε t W U).Isolated) :
    ∃ T, Star (candidate δ ε t W U) T := by
  obtain ⟨ht,hp⟩ := small_signature (F:=candidate δ ε t W U) d.small
  exact d.matching.star d.strength d.width d.chart d.regular d.symmetries
    (metric_inverse_smooth d.metric_smooth d.regular.negative) ht hp (d.geodesic hm) hr hz ho

theorem TrialData.exists_star (hr : ReducedLaw (candidate δ ε t W U))
    (hz : (candidate δ ε t W U).contracted = 0) {B : Metric}
    (hf : FarExpansion U B) (hp : 0 < farMass B) : StationaryDustTorus := by
  have ho : (candidate δ ε t W U).Isolated :=
    isolated_of_expansion d.strength hp hf
      (fun x i j => by change RelMotion.flat i j + δ^2 * U x i j = _; rw [flat_eq])
      (fun i j => (d.smooth i j).differentiable (by simp))
  exact ⟨_,d.star hm hr hz ho⟩
end Dust.Spectral
