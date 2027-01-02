import Ring.NearbyGain
import Ring.AdjacentMetric
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

theorem three_levels {t r : ℝ} {h : 1 < s} {k : 1 < t} {j : 1 < r}
    (l : t ≤ s) (m : r ≤ t) {z : StateAt h}
    {M : StateMap h} {N : StateMap k} {P : StateMap j}
    {B : ℝ × StateAt h → Metric} {C : ℝ × StateAt k → Metric} {D : ℝ × StateAt j → Metric}
    (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2))
    (hm : SimpleMotionMap h ε Y z B M)
    (hn : SimpleMotionMap k ε Y (lowerState h k l z) C N)
    (hp : SimpleMotionMap j ε Y (lowerState h j (m.trans l) z) D P)
    (hb : ∀ᶠ y in 𝓝 ((0:ℝ),z), B y = C (stateProjection h k l y))
    (hc : ∀ᶠ y in 𝓝 ((0:ℝ),lowerState h k l z), C y = D (stateProjection k j m y)) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z),
      InverseGain h k l (stateOutput k N (stateProjection h k l y)) ∧
      InverseGain k j m (stateOutput j P (stateProjection h j (m.trans l) y)) := by
  have ha' : EqOn Y (vectorValue k (positionPart k (lowerState h k l z))) (closedRegion 2) := by
    intro p hq
    rw [lower_position,lowerVector_value _ _ _ _ hq,ha hq]
  have hp' : SimpleMotionMap j ε Y (lowerState k j m (lowerState h k l z)) D P := by
    rw [lowerState_trans]
    exact hp
  have ht := (stateProjection h k l).continuous.tendsto ((0:ℝ),z)
  rw [stateProjection_apply h k l] at ht
  filter_upwards [nearby_gain l ha hm hn hb,
    ht.eventually (nearby_gain m ha' hn hp' hc)] with y hy hy'
  rw [stateProjection_trans] at hy'
  exact ⟨hy,hy'⟩

end Dust.Spectral.Spatial
