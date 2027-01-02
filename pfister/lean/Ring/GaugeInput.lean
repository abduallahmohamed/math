import Ring.GaugeEliminate
import Ring.UniformTrial
noncomputable section
namespace Dust.Spectral

def weightedInput (F : Dust.Fields) (x : Dust.Gauge.Space) : fluxCoeff :=
  (F.g x.ofLp, fun d => Matrix.of fun a b =>
    (gaugeRadius x)^2 * metricD F.g d a b x.ofLp)

def inputCoeff (P : fluxCoeff) (s : ℝ) : fluxCoeff :=
  (P.1⁻¹, fun k => Matrix.of fun i j =>
    s * ((∑ l, P.1⁻¹ k l * (P.2 i l j + P.2 j l i - P.2 l i j)) / 2))

def inputCovector (P : fluxCoeff) : gaugeVec :=
  WithLp.toLp 2 fun j => ∑ a, ∑ l, P.1⁻¹ a l * (P.2 a l j - P.2 j a l / 2)
end Dust.Spectral
