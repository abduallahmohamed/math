import Ring.FreeGraphField
import Ring.FullAcceleration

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

theorem FreeModel.residual (m : FreeModel hs bb ε Y z W v φ K)
    (low : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) u ψ)
    (hM : SimpleMotionMap k ε Y z (fun q => branchMetric hs 8 (u q) (ψ q)) M)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hp : 0 < z.2)
    (hs' : 1 < s-2) (hn : ∃ n : ℕ, s = n) (hy : BaselineChart Y)
    (ha : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2)) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), DifferentiableAt ℝ M y ∧ ∀ x ∈ closedRegion 2,
      vectorValue k (M y).1.val x = speedSq x • (vectorValue k y.2.1.val.2 x - x) +
        vectorValue k (K (freeState bb y)) x := by
  have hfield := m.graph_field low he hp hs' hn
  have ht := (freeState_smooth bb).continuous.tendsto ((0:ℝ),z)
  filter_upwards [hM.2,hfield,ht.eventually m.kick] with y hm hf hk
  refine ⟨hm.2.1,?_⟩
  intro x hx
  have hv : freeVelocity bb (freeState bb y).2.1 x = sectionVelocity (stateChart k Y z y) x :=
    freeGraph_agree hs' y.2.1 ((state_deform_c2 hs' hy z y).of_le (by norm_num))
      (turn_agree (V := fun w : ℝ × StateAt k => positionPart k w.2) (x := ((0:ℝ),z)) ha y) x hx
  rw [hm.1.1 hx,hk hx,m.graph y]
  simp only [stateMotion,regularMotion,independentKick,physicalBranch,hf,hv,
    state_accel_value hs' hy ha y x hx]
  rfl

end Dust.Spectral.Spatial
