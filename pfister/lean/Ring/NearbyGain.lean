import Ring.LinearTransfer
import Ring.LowerRep
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

theorem nearby_gain {t : ℝ} {h : 1 < s} {k : 1 < t} (l : t ≤ s)
    {z : StateAt h} {M : StateMap h} {N : StateMap k}
    {B : ℝ × StateAt h → Metric} {C : ℝ × StateAt k → Metric}
    (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2))
    (hm : SimpleMotionMap h ε Y z B M)
    (hn : SimpleMotionMap k ε Y (lowerState h k l z) C N)
    (hb : ∀ᶠ y in 𝓝 ((0:ℝ),z), B y = C (stateProjection h k l y)) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), InverseGain h k l (stateOutput k N (stateProjection h k l y)) := by
  have ht : Tendsto (stateProjection h k l) (𝓝 ((0:ℝ),z)) (𝓝 ((0:ℝ),lowerState h k l z)) :=
    (stateProjection h k l).continuous.tendsto _
  have he := hm.2.and ((ht.eventually hn.2).and hb)
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  obtain ⟨⟨_,hd,hi⟩,⟨_,hd',hi'⟩,_⟩ := hy.self_of_nhds
  apply linear_transfer l hd hd' hi hi'
  filter_upwards [hy] with p hp
  exact lower_rep ha hp.2.2 hp.1.1 hp.2.1.1

end Dust.Spectral.Spatial
