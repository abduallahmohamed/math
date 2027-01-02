import Ring.NewtonSlice
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

abbrev StateMap (k : 1 < s) := ℝ × StateAt k → mirrorDisk k × ℝ

def stateLinear (k : 1 < s) (M : StateMap k) (y : ℝ × StateAt k) :=
  (fderiv ℝ M y).comp (ContinuousLinearMap.inr ℝ ℝ (StateAt k))

def stateOutput (k : 1 < s) (M : StateMap k) (y : ℝ × StateAt k) :=
  (mirrorIn k).toContinuousLinearMap.comp (stateLinear k M y)

def SimpleMotionMap (k : 1 < s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (M : StateMap k) : Prop :=
  ContDiffAt ℝ ∞ M (0,z) ∧ ∀ᶠ y in 𝓝 ((0:ℝ),z),
    RepresentsMotion k ε Y z B y (M y) ∧ DifferentiableAt ℝ M y ∧
      (stateLinear k M y).IsInvertible

theorem SolvedTube.local_motion
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hm : ChartMirror Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    {N : StateAt k → mirrorDisk k × ℝ} (hnv : NewtonValues k ε z N)
    (hi : (fderiv ℝ N z).IsInvertible) :
    ∃ M, SimpleMotionMap k ε Y z (fun q => branchMetric hs 8 (v q) (φ q)) M := by
  obtain ⟨M,hM,hrep⟩ := h.residual he hy hm hp ha hn heq
  have ht : Tendsto (fun w => ((0:ℝ),w)) (𝓝 z) (𝓝 ((0:ℝ),z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hN : (M ∘ fun w => (0,w)) =ᶠ[𝓝 z] N := by
    filter_upwards [ht.eventually hrep,h.newton_slice he hy hm hp ha hn heq hnv] with w hw hw'
    exact hw.unique hw'
  have H := (hM.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) z)
  have inv : (stateLinear k M (0,z)).IsInvertible := by
    unfold stateLinear
    rw [← H.fderiv,hN.fderiv_eq]
    exact hi
  have hc : ContinuousAt (stateLinear k M) (0,z) :=
    (hM.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  refine ⟨M,hM,?_⟩
  filter_upwards [hrep,(hM.of_le (m := 1) (by simp)).eventually (by simp),
    hc.eventually inv.eventually_nhds] with q hq hd hi'
  exact ⟨hq,hd.differentiableAt one_ne_zero,hi'⟩

end Dust.Spectral.Spatial
