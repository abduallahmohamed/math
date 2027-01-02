import Ring.StateCompatibility
import Ring.GainBranch

noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 90000
set_option synthInstance.maxSize 4096

variable {s t r ε : ℝ} {Y : XY → XY}
    {h : 1 < s} {k : 1 < t} {j : 1 < r} {l : t ≤ s} {m : r ≤ t}
    {hs : 3/2 < s-1} {ht : 3/2 < t-1} {hr : 3/2 < r-1}
    {z : StateAt h}

theorem stateProjection_trans (h : 1 < s) (k : 1 < t) (j : 1 < r)
    (l : t ≤ s) (m : r ≤ t) (p : ℝ × StateAt h) :
    stateProjection k j m (stateProjection h k l p) = stateProjection h j (m.trans l) p := by
  rw [stateProjection_apply k j m, stateProjection_apply h k l, stateProjection_apply h j]
  exact congrArg (fun a => (p.1,a)) (lowerState_trans h k j l m p.2)

/-- Two field solves agree after projection if each agrees with a common lower solve. -/
theorem adjacent_metric
    {u : ℝ × StateAt h → Motion hs} {φ : ℝ × StateAt h → SourceArray hs 8}
    {v : ℝ × StateAt k → Motion ht} {ψ : ℝ × StateAt k → SourceArray ht 8}
    {w : ℝ × StateAt j → Motion hr} {χ : ℝ × StateAt j → SourceArray hr 8}
    (ha : StateAgreement h j (m.trans l) hs hr ε Y z)
    (hb : StateAgreement k j m ht hr ε Y (lowerState h k l z))
    (hu : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart h Y z)
      Prod.fst (fun y => y.2.2) u φ)
    (hv : SolvedTube ht 8 ε ((0:ℝ),lowerState h k l z) (stateChart k Y (lowerState h k l z))
      Prod.fst (fun y => y.2.2) v ψ)
    (hw : SolvedTube hr 8 ε ((0:ℝ),lowerState h j (m.trans l) z)
      (stateChart j Y (lowerState h j (m.trans l) z)) Prod.fst (fun y => y.2.2) w χ) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), branchMetric hs 8 (u y) (φ y) =
      branchMetric ht 8 (v (stateProjection h k l y)) (ψ (stateProjection h k l y)) := by
  let P := fun a : StateAt j => SolvedTube hr 8 ε ((0:ℝ),a)
    (stateChart j Y a) Prod.fst (fun y => y.2.2) w χ
  have hb' := hb v ψ w χ hv (Eq.mpr (congrArg P (lowerState_trans h k j l m z)) hw)
  have hp := (stateProjection h k l).continuous.tendsto ((0:ℝ),z)
  rw [stateProjection_apply h k l] at hp
  apply ((ha u φ w χ hu hw).and (hp.eventually hb')).mono
  intro y hy
  have eq := congrArg (fun p => branchMetric hr 8 (w p) (χ p)) (stateProjection_trans h k j l m y)
  exact hy.1.trans (hy.2.trans eq).symm

end Dust.Spectral.Spatial
