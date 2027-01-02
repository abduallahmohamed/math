import Ring.GaugeInput

noncomputable section
namespace Dust.Spectral
variable {δ ε t : ℝ} {W : Finite.XY → Finite.XY} {U : Metric}

theorem inputCoeff_eq (_d : TrialData δ ε t W U) (x : Dust.Gauge.Space) :
    let F := candidate δ ε t W U
    inputCoeff (weightedInput F x) (gaugeRadius x)⁻¹ = gaugeCoeff F x.ofLp (gaugeRadius x) := by
  intro F
  have hr : 0 < gaugeRadius x := by unfold gaugeRadius; positivity
  have hi : (F.g x.ofLp)⁻¹ = F.gi x.ofLp := rfl
  refine Prod.ext rfl ?_
  funext k
  ext i j
  simp only [inputCoeff, weightedInput, gaugeCoeff, Matrix.of_apply, hi, Dust.Fields.Γ,
    metricD, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

private theorem inputCovector_aux (F : Dust.Fields) (x : Gauge.Space)
    (hi : (F.g x.ofLp)⁻¹ = F.gi x.ofLp) (h : CurrentRegular F) :
    inputCovector (weightedInput F x) = (gaugeRadius x)^2 • asEuclid F.gaugeCovector x := by
  apply WithLp.ofLp_injective
  funext j
  simp only [inputCovector, weightedInput, Matrix.of_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, asEuclid, hi,
    gauge_lower h.symm h.inverse, Finset.mul_sum, gaugeSlot, metricD]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem inputCovector_eq (d : TrialData δ ε t W U) (x : Dust.Gauge.Space) :
    let F := candidate δ ε t W U
    inputCovector (weightedInput F x) = (gaugeRadius x)^2 • asEuclid F.gaugeCovector x := by
  exact inputCovector_aux (candidate δ ε t W U) x rfl d.regular

end Dust.Spectral
