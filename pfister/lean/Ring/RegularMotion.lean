import Ring.CandidateRegular
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

variable {U : Metric}

def regularMotion (δ ε t : ℝ) (W : XY → XY) (U : Metric) (a : XY) :=
  let x := atMeridian ε W a
  let b := rateAt δ (radiusAt ε W a) (√(t/ε)) (sectionVelocity W a) (U x)
  speedSq a • turnAccel (deform W) a +
    RelMotion.force U (trialMetric δ U x)⁻¹ x ε δ
      (radiusAt ε W a) b (sectionVelocity W a)

lemma flat_inverse : RelMotion.flat⁻¹ = RelMotion.flat := by
  have h : RelMotion.flat * RelMotion.flat = 1 := by
    rw [RelMotion.flat,Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hi : IsUnit RelMotion.flat.det := by rw [flat_det]; simp
  exact (show RelMotion.flat⁻¹ = RelMotion.flat⁻¹ * (RelMotion.flat * RelMotion.flat)
    by rw [h,mul_one]).trans (Matrix.nonsing_inv_mul_cancel_left _ _ hi)

theorem regularMotion_zero (he : 0 < ε) (ht : 0 ≤ t) {a : XY}
    (hr : 0 < radiusAt ε W a)
    (hgrad : (-(ε/2) * partialD 1 (fun z => U z 0 0) (atMeridian ε W a),
      -(ε/2) * partialD 3 (fun z => U z 0 0) (atMeridian ε W a)) = ringField ε W a) :
    regularMotion 0 ε t W U a = 0 ↔
    speedSq a • turnAccel (deform W) a + ringField ε W a = (t/(radiusAt ε W a)^3,0) := by
  unfold regularMotion
  dsimp only [trialMetric]
  rw [perturbed_zero,flat_inverse,(clock_initial hr _ _ _).2.2.1]
  exact motion_zero U _ _ _ _ he ht hr hgrad

theorem TrialData.motion_eq (d : TrialData δ ε t W U) {a : XY} (ha : rad a ≤ 1) :
    MotionResidual δ ε W (candidate δ ε t W U) U a = regularMotion δ ε t W U a := by
  unfold MotionResidual
  rw [d.matching.rate_eq d.strength d.width d.chart ha]
  rfl

theorem TrialData.geodesic (d : TrialData δ ε t W U)
    (hm : ∀ a, rad a < 1 → regularMotion δ ε t W U a = 0) :
    let F := candidate δ ε t W U
    ∀ x ∈ F.support, ∀ i, F.acceleration i x = 0 := by
  exact d.matching.free_fall d.strength d.width d.chart d.regular d.symmetries
    (fun _ _ _ => rfl) (fun i j => (d.smooth i j).differentiable (by simp))
    (small_signature (F:=candidate δ ε t W U) d.small).2
    (metric_inverse_smooth d.metric_smooth d.regular.negative)
    (fun a ha => (d.motion_eq ha.le).trans (hm a ha))

end Dust.Spectral
