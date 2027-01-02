import Ring.SliceData
import Ring.FreeResidual
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {Y : XY → XY} {hs : 3/2 < s-1} {bb : 1 < s-1} {k : 1 < s}
    {z : StateAt k}
    {W : FreeState bb → XY → XY} {v : FreeState bb → Motion hs}
    {φ : FreeState bb → SourceArray hs 8} {K : FreeState bb → DiskVector k}
    {u : ℝ × StateAt k → Motion hs} {ψ : ℝ × StateAt k → SourceArray hs 8}
    {M : StateMap k}

theorem FreeModel.slice_data (m : FreeModel hs bb ε Y z W v φ K)
    (low : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) u ψ)
    (hM : SimpleMotionMap k ε Y z (fun q => branchMetric hs 8 (u q) (ψ q)) M)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hp : 0 < z.2)
    (hs' : 1 < s-2) (hn : ∃ n : ℕ, s = n) (hy : BaselineChart Y)
    (ha : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2)) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), SliceData bb M y (freeSlice bb K y) := by
  have hr := m.residual low hM he hp hs' hn hy ha
  filter_upwards [m.slice_smooth,hr,hr.eventually_nhds] with y hs' h₁ h₂
  refine ⟨hs',h₁.1,?_⟩
  have ht : Tendsto (fun w => (y.1,w,y.2.2)) (𝓝 y.2.1) (𝓝 y) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually h₂] with w hw
  exact hw.2

end Dust.Spectral.Spatial
