import Ring.EinsteinSource
import Ring.ScaleField
import Ring.QuadTransport
noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 650000

def zoom (p : Space) (ρ : ℝ) (g : Metric) : Metric := fun x => g (p + ρ • x)

theorem zoom_trace (p : Space) (ρ : ℝ) {g : Metric}
    (hg : ∀ i j, ContDiff ℝ 2 (fun x => g x i j)) (I : Tensor) (i j : Index) (x : Space) :
    metricTraceD2 (zoom p ρ g) I i j x = ρ^2 * metricTraceD2 g I i j (p + ρ • x) := by
  unfold metricTraceD2 zoom
  simp only [zoom_second p ρ (hg i j),Finset.mul_sum,mul_left_comm (ρ^2)]

def zoomRhs (δ : ℝ) (g M : Metric) (x : Space) (i j : Index) :=
  let I := (trialMetric δ g x)⁻¹
  M x i j + (metricTraceD2 g Dust.flat i j x - metricTraceD2 g I i j x) +
    2 * δ^2 * quadRic g I i j x

theorem zoom_source (p : Space) (ρ : ℝ) {g : Metric} {δ ε t : ℝ} {W : XY → XY}
    (hg : ∀ i j, ContDiff ℝ 2 (fun x => g x i j))
    (he : ∀ x i j, spaceLap (fun y => g y i j) x = einsteinSource δ ε t W g x i j)
    (x : Space) (i j : Index) :
    spaceLap (fun y => zoom p ρ g y i j) x =
      zoomRhs δ (zoom p ρ g) (ρ^2 • zoom p ρ (spatialMatterRhs δ ε t W g)) x i j := by
  let y := p + ρ • x
  let I := (trialMetric δ g y)⁻¹
  have hq : quadRic (zoom p ρ g) I i j x = ρ^2 * quadRic g I i j y :=
    quad_transport (fun d a b => zoom_partial p ρ (hg a b) d x) I i j
  refine (traceD2_flat (zoom p ρ g) i j x).symm.trans ((zoom_trace p ρ hg Dust.flat i j x).trans ?_)
  rw [traceD2_flat,he]
  change ρ^2 * (spatialMatterRhs δ ε t W g y i j +
    (metricTraceD2 g Dust.flat i j y - metricTraceD2 g I i j y) +
    2 * δ^2 * quadRic g I i j y) =
    ρ^2 * spatialMatterRhs δ ε t W g y i j +
    (metricTraceD2 (zoom p ρ g) Dust.flat i j x - metricTraceD2 (zoom p ρ g) I i j x) +
    2 * δ^2 * quadRic (zoom p ρ g) I i j x
  rw [hq,zoom_trace p ρ hg Dust.flat i j x,zoom_trace p ρ hg I i j x]
  unfold y
  ring

end Dust.Spectral.Spatial
