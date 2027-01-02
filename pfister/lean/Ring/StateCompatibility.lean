import Ring.StateAgreement
import Ring.CompareProjected
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 560000

theorem state_compatibility {t : ℝ} {h : 1 < s} (k : 1 < t) (l : t ≤ s)
    (hs : 3/2 < s-1) (ht : 3/2 < t-1) (ha : 5 ≤ s) (hk : t = 4)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) {z : StateAt h}
    (hy : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2)) (hp : 0 < z.2) :
    StateAgreement h k l hs ht ε Y z := by
  intro u φ v ψ high low
  have hδ : (Prod.fst : ℝ × StateAt k → ℝ) ∘ stateProjection h k l =
      (Prod.fst : ℝ × StateAt h → ℝ) := by funext q; rw [Function.comp_apply,stateProjection_apply]
  have hτ : (fun y : ℝ × StateAt k => y.2.2) ∘ stateProjection h k l =
      (fun y : ℝ × StateAt h => y.2.2) := by
    funext q
    rw [Function.comp_apply,stateProjection_apply,lower_t]
  refine compare_projected (ι := stateProjection h k l) (Z := stateChart h Y z)
    (p := ((0:ℝ),z)) (u := u) (φ := φ) hk hδ hτ low high
    (stateProjection h k l).contDiff.contDiffAt (stateProjection_apply _ _ _ _) ?_ (stateChart_agree k l hy)
    ha he contDiffAt_fst rfl ?_
  · unfold stateChart
    rw [turn_origin,turn_origin]
  · have hd : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt k => y.2.2) ((0:ℝ),lowerState h k l z) :=
      contDiffAt_snd.snd
    have hp' : 0 < (lowerState h k l z).2 := by rw [lower_t]; exact hp
    exact (hd.div_const ε).sqrt (div_pos hp' he.1).ne'

end Dust.Spectral.Spatial
