import Ring.CandidateStar
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

theorem smooth_stationary_partial {v : Space → ℝ} (h : ContDiff ℝ ∞ v) (i : Index) :
    ContDiff ℝ ∞ (partialD i v) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_gauge_lift (hg : ∀ i j, ContDiff ℝ ∞ (fun x => f.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => f.gi x i j)) (a b : Index) :
    ContDiff ℝ ∞ (f.traceLift f.gaugeCorrection a b) := by
  have hc (i j k : Index) : ContDiff ℝ ∞ (f.Γ i j k) := by
    unfold Fields.Γ
    apply ContDiff.div_const
    apply ContDiff.sum
    intro l _
    exact (hi i l).mul (((smooth_stationary_partial (hg l k) j).add
      (smooth_stationary_partial (hg l j) k)).sub (smooth_stationary_partial (hg j k) l))
  have hh (k : Index) : ContDiff ℝ ∞ (f.contracted k) := by
    unfold Fields.contracted
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact (hi i j).mul (hc k i j)
  have hv (i : Index) : ContDiff ℝ ∞ (f.gaugeCovector i) := by
    unfold Fields.gaugeCovector Dust.lower
    apply ContDiff.sum
    intro j _
    exact (hg i j).mul (hh j)
  have hd (i j : Index) : ContDiff ℝ ∞ (f.gaugeDerivative i j) := by
    unfold Fields.gaugeDerivative
    apply (smooth_stationary_partial (hv j) i).sub
    apply ContDiff.sum
    intro k _
    exact (hc k i j).mul (hv k)
  have hr (i j : Index) : ContDiff ℝ ∞ (f.raiseBoth f.gaugeCorrection i j) := by
    unfold Fields.raiseBoth
    apply ContDiff.sum
    intro k _
    apply (hi i k).mul
    apply ContDiff.sum
    intro l _
    exact (hi j l).mul (((hd k l).add (hd l k)).div_const 2)
  unfold Fields.traceLift Fields.metricTrace
  apply (hr a b).sub
  apply ContDiff.div_const
  apply (hi b a).mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (hg i j).mul (hr i j)

theorem TrialData.gauge_of_bianchi {U : Metric} (d : TrialData δ ε t W U)
    (hm : MotionLaw δ ε t W U) (hr : ReducedLaw (candidate δ ε t W U)) :
    let F := candidate δ ε t W U
    (∀ x b, F.divUpper (F.traceLift F.ric) b x = 0) →
    ∀ x b, F.divUpper (F.traceLift F.gaugeCorrection) b x = 0 := by
  intro F hb
  exact d.gauge_divergence hm hr hb fun i j =>
    (smooth_gauge_lift (f:=F) d.metric_smooth
      (metric_inverse_smooth d.metric_smooth d.regular.negative) i j).differentiable (by simp)
end Dust.Spectral
