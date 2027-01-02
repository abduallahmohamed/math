import Ring.MatterTransfer
import Ring.MatterLocal
import Ring.OuterMatter
import Ring.StateMatch
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000



variable {s ε r : ℝ} {hs : 3/2 < s-1} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {W : E → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion hs} {φ : E → SourceArray hs r}


theorem SolvedTube.smooth_shift {b : ℝ} {χ : ShiftCut b} (L : ScalarOp)
    (h : SolvedTube hs r ε x W δ τ v φ) (ha : 3/2 < s-4)
    (hd : Tendsto δ (𝓝 x) (𝓝 0)) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hχ : ∀ z, 1 ≤ radial z → χ.val z = 0) :
    ∀ᶠ y in 𝓝 x, let H := physicalBranch hs r (v y) (φ y);
                  SmoothMatch (W y) → AxialMetric H →
                  (∀ a, rad a ≤ 1 → MatterRegion (δ y) (radiusAt ε (W y) a) ε (areaAt (W y) a)
                    (sectionVelocity (W y) a) (onRing ε (W y) H a)) →
                  ∀ p, ShiftEquation χ L (slotsOf H) p := by
  have hm := inner_vacuum_model hχ
  filter_upwards [h.matter_shift L ha hd hm,h.vacuum_shift L ha hd hm,h.zoom_law ha,h.labels]
    with y hy hv hg hl
  intro H hw hu hp p
  obtain ⟨Z,hZ,hb,_⟩ := hw
  have eq := chart_matter he ⟨hl.1,hl.2.1⟩ (chart_ok hb) hZ (δ y) (τ y) H
  rcases le_or_gt (rad (tubeLabel ε Z p)) 1 with hx|hx
  · apply hy
    rw [eq]
    exact matter_local hχ he hb hu (fun d => hg.1 d.1 d.2) (matter_transfer hZ hp) p hx
  apply hv
  rw [eq]
  exact outer_matter he hb _ _ H hx

end Dust.Spectral.Spatial
