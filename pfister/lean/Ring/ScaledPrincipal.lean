import Ring.ReducedPrincipal
import Ring.ScaleSlots
import Ring.CandidateStar
noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral
section
variable {g H : Metric} {s : ℝ}
    (he : ∀ x i j, g x i j = Dust.flat i j + s * H x i j)
    (hh : ∀ i j, ContDiff ℝ ∞ (fun x => H x i j))
include he hh

lemma quadRic_scale (I : Tensor) (b c : Index) (x : Space) :
    quadRic g I b c x = s^2 * quadRic H I b c x := by
  have hΓ (i j k : Index) : slotGamma g I i j k x = s * slotGamma H I i j k x := by
    simp only [slotGamma,lowerSlot_scale he hh,Finset.mul_sum,mul_left_comm s]
  have hG (i : Index) : slotGauge g I i x = s * slotGauge H I i x := by
    simp only [slotGauge,gaugeSlot_scale he hh,Finset.mul_sum,mul_left_comm s]
  have hp : gammaProducts g I b c x = s^2 * gammaProducts H I b c x := by
    simp only [gammaProducts,hΓ,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hq (i j : Index) : gaugeProducts g I i j x = s^2 * gaugeProducts H I i j x := by
    simp only [gaugeProducts,hΓ,hG,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [quadRic,hp,hq,slopePair_scale he hh,← Finset.mul_sum]
  ring
end

theorem TrialData.reduced_scaled {δ ε t : ℝ} {W : XY → XY} {U : Metric}
    (d : TrialData δ ε t W U) (b c : Index) (x : Space) :
    let f := candidate δ ε t W U
    f.reducedRic b c x = (δ^2)^2 * quadRic U (f.gi x) b c x -
      δ^2 * metricTraceD2 U (f.gi x) b c x / 2 := by
  intro f
  have he : ∀ y i j, f.g y i j = Dust.flat i j + δ^2 * U y i j := by
    intro y i j
    change RelMotion.flat i j + δ^2 * U y i j = _
    rw [RelMotion.flat_eq]
  rw [reduced_principal (f:=f) d.metric_smooth
    (metric_inverse_smooth d.metric_smooth d.regular.negative) d.regular.symm d.regular.inverse,
    quadRic_scale he d.smooth, traceD2_scale he d.smooth]

end Dust.Spectral
