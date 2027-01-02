import Ring.GaugeMinimal
import Ring.FluxSmall
import Ring.FluxIdentify
import Ring.NullFlux
import Ring.EuclidGauge
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1500000

def gaugeNeighborhood : Set fluxCoeff :=
  {K | ∀ P, jetError K P ≤ (1/10:ℝ)^2 * jetEnergy P}

theorem gauge_neighborhood : gaugeNeighborhood ∈ 𝓝 flatCoeff :=
  jet_small (by norm_num : (0:ℝ) < 1/10)

def GaugeBounds (F : Dust.Fields) : Prop :=
  (∀ x : Dust.Gauge.Space, gaugeCoeff F x.ofLp (gaugeRadius x) ∈ gaugeNeighborhood) ∧
  Dust.Gauge.Decays (asEuclid F.gaugeCovector)

theorem eliminate_gauge {F : Dust.Fields}
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
    (hs : ∀ x i j, F.g x i j = F.g x j i)
    (hinv : ∀ x, F.g x * F.gi x = 1)
    (h : ∀ x b, F.divUpper (F.traceLift F.gaugeCorrection) b x = 0)
    (hb : GaugeBounds F) : F.contracted = 0 := by
  obtain ⟨hk,dc⟩ := hb
  let C := asEuclid F.gaugeCovector
  let D := fun i => asEuclid (spaceGrad F.gaugeCovector i)
  let A := fun i => asEuclid (correctedFlux F i)
  let DA := fun i => asEuclid (spaceGrad (correctedFlux F i) i)
  let S := asEuclid (connectionSource F)
  have hc := smooth_covector hg hi
  have ha := smooth_corrected hg hi
  have hd (i : Fin 3) : Continuous (D i) :=
    euclid_cont fun b => (smooth_stationary_partial (hc b) i.succ).continuous
  have hf (i : Fin 3) : Continuous (A i) := euclid_cont fun b => (ha i b).continuous
  have hdf (i : Fin 3) : Continuous (DA i) :=
    euclid_cont fun b => (smooth_stationary_partial (ha i b) i.succ).continuous
  have hp (x : Dust.Gauge.Space) : ∑ i, DA i x = S x := by
    ext b
    let L := EuclideanSpace.proj b (𝕜:=ℝ)
    change L (∑ i, DA i x) = _
    rw [map_sum]
    exact flux_divergence hg hi h x.ofLp b
  have he := fun x => jet_estimate hs hinv (η:=1/10) x (hk x)
  apply gauge_from_euclid hinv
  exact Dust.Gauge.vanishes_minimal (C:=C)
    (euclid_cont fun b => (hc b).continuous) hd hf hdf dc
    (euclid_deriv hc) (fun i => euclid_deriv (ha i) i) hp he

theorem TrialData.gauge_zero {δ ε t : ℝ} {W : Finite.XY → Finite.XY} {U : Metric}
    (d : TrialData δ ε t W U) (hm : MotionLaw δ ε t W U)
    (hr : ReducedLaw (candidate δ ε t W U)) (hb : GaugeBounds (candidate δ ε t W U)) :
    (candidate δ ε t W U).contracted = 0 :=
  eliminate_gauge d.metric_smooth (metric_inverse_smooth d.metric_smooth d.regular.negative)
    d.regular.symm d.regular.inverse (d.gauge_conserved hm hr) hb

end Dust.Spectral
