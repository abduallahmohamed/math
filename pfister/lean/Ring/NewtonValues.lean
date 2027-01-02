import Ring.ThinValue
import Ring.NearChart
import Ring.StateFamily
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
variable {n : ℕ}

def NewtonValues (k : 1 < s) (ε : ℝ) (z : StateAt k)
    (N : StateAt k → mirrorDisk k × ℝ) : Prop :=
  ∀ᶠ w in 𝓝 z, let u := vectorValue k (positionPart k w);
    (∃ c : NNReal, LocalChart u c (closedRegion (3/2))) ∧
    (N w).2 = centerMap k (positionPart k w) ∧
    ∀ᵐ p ∂volume, p ∈ closedRegion 2 →
      vectorValue k (N w).1.val p =
        speedSq p • (vectorValue k w.1.val.2 p - p) + ringField ε u p -
          (w.2 / (1+ε*(deform u p).1)^3,0)

theorem newton_values_near (b : 1 < s-1) (ha : 1 < s-2) (hn : s ≤ 2*n) :
    ∃ t ∈ 𝓝 (0 : StateAt k), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, SimpleMirror b hn ⟨e,he⟩ z →
        NewtonValues k e z (mirrorNewton b hn ⟨e,he⟩) := by
  obtain ⟨u,hu,hv⟩ := thin_value b hn
  obtain ⟨t,ht,ho,ht0⟩ := mem_nhds_iff.mp (inter_mem hu (near_chart ha))
  refine ⟨t,ho.mem_nhds ht0,?_⟩
  filter_upwards [hv] with e h
  intro he z hz hm
  filter_upwards [ho.mem_nhds hz,hm.1] with w hw heq
  refine ⟨(ht hw).2,?_,?_⟩
  · have h2 := congrArg Prod.snd heq
    change centerMap k (positionPart k w) + 0 = _ at h2
    rw [add_zero] at h2
    exact h2.symm
  have h1 := h he w (ht hw).1
  rw [heq] at h1
  exact h1

end Dust.Spectral.Spatial
