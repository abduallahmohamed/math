import Ring.ZoomSource
import Ring.SolvedTube
import Ring.BranchFour
noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 850000

theorem SolvedTube.zoom_law {s ε r : ℝ} {hs : 3/2 < s-1} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {W : E → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion hs} {φ : E → SourceArray hs r}
    (h : SolvedTube hs r ε x W δ τ v φ) (ha : 3/2 < s-4) :
    ∀ᶠ y in 𝓝 x,
      let H := physicalBranch hs r (v y) (φ y)
      let M := spatialMatterRhs (δ y) ε (τ y) (W y) H
      (∀ i j, ContDiff ℝ 4 (fun z => H z i j)) ∧
      ∀ (p : Space) (ρ : ℝ) (q : Space) (i j : Index),
        spaceLap (fun z => zoom p ρ H z i j) q =
          zoomRhs (δ y) (zoom p ρ H) (ρ^2 • zoom p ρ M) q i j := by
  have ht : Tendsto v (𝓝 x) (𝓝 0) := h.motion.2.1 ▸ h.motion.1.continuousAt.tendsto
  filter_upwards [h.law,ht.eventually (branch_classical hs r),
    ht.eventually (branch_four hs ha r)] with y hy hf h4
  refine ⟨h4 (φ y),?_⟩
  intro p ρ
  refine zoom_source (g:=physicalBranch hs r (v y) (φ y)) (δ:=δ y) (ε:=ε) (t:=τ y) (W:=W y) p ρ (fun i j => (hf (φ y) i j).1) ?_
  intro q i j
  exact (congrFun (hf (φ y) i j).2 q).trans
    (congrArg (fun B : Metric => B q i j) hy)

end Dust.Spectral.Spatial
