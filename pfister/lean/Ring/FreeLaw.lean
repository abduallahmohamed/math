import Ring.FreeKick
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open Dust.RelMotion
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {δ ε t : ℝ} {W Y V : XY → XY} {wgt : XY → ℝ} {H : Metric}

variable {b : ℝ} {bb : 1 < b-1} {q : FreeArgs bb} {U : XY → XY} {p : XY}

def freeSource (bb : 1 < b-1) (δ ε t : ℝ) (W : XY → XY) (q : FreeArgs bb) (H : Metric) : Metric :=
  fun x => Matrix.of (zoomRhs δ H (independentMatter δ ε t W
    (freeVelocity bb q) (freeWeight bb q) H) x)

def FreeLaw (bb : 1 < b-1) (δ ε t : ℝ) (W : XY → XY) (q : FreeArgs bb) (B : Metric) : Prop :=
  B = freeSource bb δ ε t W q (poissonMetric B)

theorem free_source_eq (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W) (hy : ChartOK Y)
    (hu : EqOn U Y (closedRegion 2)) (hq : FreeTrace bb U p q)
    (hc : EqOn W (freePosition bb q) (closedRegion 2)) (hp : rad p ≤ 1/2)
    (δ t : ℝ) (H : Metric) :
    freeSource bb δ ε t W q H = einsteinSource δ ε t Y H := by
  unfold freeSource
  rw [free_source_shift he hw hy hu hq hc hp]
  rfl

theorem free_law_iff (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W) (hy : ChartOK Y)
    (hu : EqOn U Y (closedRegion 2)) (hq : FreeTrace bb U p q)
    (hc : EqOn W (freePosition bb q) (closedRegion 2)) (hp : rad p ≤ 1/2)
    (δ t : ℝ) (B : Metric) :
    FreeLaw bb δ ε t W q B ↔ SourceLaw δ ε t Y B := by
  unfold FreeLaw SourceLaw
  rw [free_source_eq he hw hy hu hq hc hp]

end Dust.Spectral.Spatial
