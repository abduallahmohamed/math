import Ring.OuterMatter
import Ring.TubeVelocity
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open Dust.RelMotion
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {δ ε t : ℝ} {W Y V : XY → XY} {wgt : XY → ℝ} {H : Metric}

def independentMatter (δ ε t : ℝ) (W V : XY → XY) (wgt : XY → ℝ) (H : Metric) : Metric :=
  fun x =>
    let a := undo W (sectionAt ε x)
    let R := radiusAt ε W a
    let G := onRing ε W H a
    let L := Real.sqrt (t/ε)
    let u := maskedVelocity 1 R (fourVelocity δ R L (V a) G) x
    let ρ := scaledDensity (perturbed δ G) (gammaAt δ R L (V a) G) R ε (areaAt W a) (wgt a)
    Matrix.of (matterRhs (trialMetric δ H x) u ρ)

theorem independent_zero (δ ε t : ℝ) (W V : XY → XY) (wgt : XY → ℝ) (H : Metric)
    (x : Space) (h : wgt (undo W (sectionAt ε x)) = 0) :
    independentMatter δ ε t W V wgt H x = 0 := by
  ext i j
  simp [independentMatter,h,scaledDensity,matterRhs]

theorem independent_graph (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W)
    (δ t : ℝ) (H : Metric) :
    independentMatter δ ε t W (sectionVelocity W) density H = spatialMatterRhs δ ε t W H := by
  funext x
  by_cases h : rad (undo W (sectionAt ε x)) ≤ 1
  · ext i j
    simp only [independentMatter,spatialMatterRhs,spatialScaledDensity,spatialDensity,
      ← chart_section he hw,candidate,extendVelocity,cutLabel,velocityCut_one h,one_mul,
      ringVelocity,maskedVelocity,Matrix.of_apply]
  have hz : density (undo W (sectionAt ε x)) = 0 :=
    normalizedWeight_spec.1.vacuum _ (le_of_not_ge h)
  rw [independent_zero _ _ _ _ _ _ _ _ hz]
  ext i j
  simp [spatialMatterRhs,spatialScaledDensity,spatialDensity,← chart_section he hw,hz,
    scaledDensity,matterRhs]

end Dust.Spectral.Spatial
