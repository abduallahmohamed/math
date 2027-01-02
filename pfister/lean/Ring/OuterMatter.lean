import Ring.MatterTubeShift
import Ring.ChartLaws
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000


theorem outer_matter {ε : ℝ} {W : XY → XY} (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : BaselineChart W) (δ t : ℝ) (H : Metric) {p : Space}
    (hp : 1 < rad (tubeLabel ε W p)) :
    ∀ᶠ q in 𝓝 p, spatialMatterRhs δ ε t W H q = 0 := by
  have hc : Continuous (tubeLabel ε W) := by
    rw [show tubeLabel ε W = undo W ∘ sectionAt ε from funext fun x => (undo_section he hw x).symm]
    exact hw.inverse.continuous.comp (by unfold sectionAt cylR; fun_prop)
  filter_upwards [(rad_cont.comp hc).continuousAt.eventually (lt_mem_nhds hp)] with q hq
  have hz : density (sectionAt ε (revolve ε (undo W) q)) = 0 :=
    normalizedWeight_spec.1.vacuum _ hq.le
  apply Matrix.ext
  intro i j
  simp [spatialMatterRhs,spatialScaledDensity,spatialDensity,scaledDensity,matterRhs,hz]

end Dust.Spectral.Spatial
