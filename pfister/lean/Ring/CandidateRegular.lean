import Ring.Candidate
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

open MeasureTheory
variable {U : Metric} (d : TrialData δ ε t W U)
include d

lemma TrialData.metric_smooth (i j : Index) :
    ContDiff ℝ ∞ (fun x => trialMetric δ U x i j) :=
  contDiff_const.add (contDiff_const.mul (d.smooth i j))

theorem TrialData.regular : CurrentRegular (candidate δ ε t W U) := by
  have hn (x : Space) : (trialMetric δ U x).det < 0 := close_det_neg (d.small x)
  refine ⟨?_,metric_inverse hn,hn,d.metric_smooth,?_,d.matching.spatial.smooth⟩
  · intro x i j
    change RelMotion.flat i j + δ^2 * U x i j = RelMotion.flat j i + δ^2 * U x j i
    rw [d.symmetric x i j]
    by_cases h : i = j
    · rw [h]
    simp [RelMotion.flat,h,Ne.symm h]
  intro i
  apply extendVelocity_smooth d.width d.chart (v:=ringVelocity δ ε t W U)
  intro a ha
  exact (clock_regular (contDiffAt_const (c:=δ)) (radiusAt_smooth d.chart ε).contDiffAt
    (contDiffAt_const (c:=√(t/ε))) (sectionVelocity_smooth d.chart.smooth).contDiffAt
    (H:=onRing ε W U) (fun k l => (d.ring_smooth k l).contDiffAt) (d.clock a ha)).2.2

lemma TrialData.symmetries : AxialFields (candidate δ ε t W U) :=
  ⟨d.axial,fun θ x _ => extendVelocity_spin ε W _ θ x⟩

theorem TrialData.conservation : ∀ x, (candidate δ ε t W U).continuity x = 0 :=
  d.matching.conserved d.strength d.width d.chart d.regular d.symmetries

theorem TrialData.mass :
    (∫ x, restIntegrand (candidate δ ε t W U) x) = π * δ^2 :=
  d.matching.spatial_mass d.width d.chart d.axial d.symmetries.flow
end Dust.Spectral
