import Ring.SliceBoth
import Ring.SliceResidual
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {s a b ε : ℝ} {bs : 1 < s-1} {ba : 1 < a-1} {bb : 1 < b-1}
    {k : 1 < s} {i : 1 < a} {j : 1 < b} {U G Y : XY → XY}

theorem slice_estimates (l : b ≤ a) (m : a ≤ s) (hs : 6 ≤ s) (ha : 3 < a) (ha' : a ≤ 5)
    (hb : 3 < b) {N : StateMap i} {P : StateMap j} {z : StateAt k}
    {B : ℝ × StateAt k → Metric}
    (F : FreeState bb → DiskVector j) (G' : FreeState ba → DiskVector i)
    (R : FreeState bs → DiskVector k)
    (hf : ∀ᶠ y in 𝓝 ((0:ℝ),lowerState k j (l.trans m) z), SliceData bb P y (freeSlice bb F y))
    (hg : ∀ᶠ y in 𝓝 ((0:ℝ),lowerState k i m z), SliceData ba N y (freeSlice ba G' y))
    (hr : ∀ᶠ y in 𝓝 ((0:ℝ),z), ContDiffAt ℝ ∞ (freeSlice bs R y) (graphInput bs y.2.1))
    (hfg : ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ᶠ q in 𝓝 (graphInput ba (stateProjection k i m y).2.1),
      freeSlice bb F (stateProjection k j (l.trans m) y) (freeLower ba bb l q) =
        lowerVector i j l (freeSlice ba G' (stateProjection k i m y) q))
    (hgr : ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ᶠ q in 𝓝 (graphInput bs y.2.1),
      freeSlice ba G' (stateProjection k i m y) (freeLower bs ba m q) =
        lowerVector k i m (freeSlice bs R y q))
    (hv : ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U →
      ReadsKick ba (freeSlice ba G' (stateProjection k i m y)) U
        (kickForce y.1 ε y.2.2 (stateChart k Y z y) (poissonMetric (B y)) 0)) :
    FreeEstimates bs ba bb k i j l m ε Y z B N P := by
  have ht (d : ℝ) (hd : 1 < d) (h : d ≤ s) :
      Tendsto (stateProjection k hd h) (𝓝 ((0:ℝ),z)) (𝓝 ((0:ℝ),lowerState k hd h z)) := by
    simpa only [stateProjection_apply] using (stateProjection k hd h).continuous.tendsto ((0:ℝ),z)
  filter_upwards [(ht b j (l.trans m)).eventually hf,(ht a i m).eventually hg,hr,hfg,hgr,hv]
    with y h₁ h₂ h₃ h₄ h₅ h₆
  intro _ _ W H G U hu
  exact slice_both l m hs ha ha' hb hu h₁ h₂ h₃ h₄ h₅ (h₆ U hu)

end Dust.Spectral.Spatial
