import Ring.MaskOrders

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Dust.Finite

theorem AngleRegular.smooth {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [LocallyCompactSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X} {f : Angular → X → F} (ho : IsOpen U) (hf : AngleRegular U f)
    {e : ℝ} (he : e ∈ Icc 0 (1/24:ℝ)) : ContDiffOn ℝ ∞ (angleAvg f e) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hp => (hf.deriv ho he hp).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun _ hp => (hf.deriv ho he hp).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, (ih hf.diff).congr (fun _ hp => (hf.deriv ho he hp).fderiv)⟩

end Dust.Finite
namespace Dust.Spectral
open Dust.Finite

lemma masked_smooth {p : XY × XY} (hp : p.2 ∈ closedRegion 2) {f : XY × XY → ℝ}
    (hf : ContDiffOn ℝ ∞ f pairDomain) : ContDiffAt ℝ ∞ (masked f) p := by
  by_cases h : p ∈ maskPairs
  · exact (bandMask_smooth.comp contDiff_fst).contDiffAt.mul
      (hf.contDiffAt (pair_open.mem_nhds (mask_away h)))
  have hz : masked f =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
    filter_upwards [masked_eq h hp f (fun _ => 0)] with x hx
    simpa [masked] using hx
  exact contDiffAt_const.congr_of_eventuallyEq hz

theorem masked_radial (a b : ℝ) {e : ℝ} (he : 0 < e) (hu : e ≤ 1/24)
    {p : XY × XY} (hp : p.2 ∈ closedRegion 2) :
    ContDiffAt ℝ ∞ (masked (fun r => sample id (radialPart e a b) r.2 r.1)) p := by
  let f := fun q r => angleKernel a b q (pairData r)
  have h : AngleRegular pairDomain f := by
    intro q hq y hy
    exact (angle_smooth a b hq (show pairData y ∈ away from hy)).comp
      (f := fun r : Angular × XY × XY => (r.1,pairData r.2)) (q,y) (by unfold pairData; fun_prop)
  exact masked_smooth hp ((h.smooth pair_open ⟨he.le,hu⟩).congr
    (fun r _ => (avg_force he a b (pairData r)).symm))

theorem masked_flat (a b : ℝ) {p : XY × XY} (hp : p.2 ∈ closedRegion 2) :
    ContDiffAt ℝ ∞ (masked (flatPair a b)) p := by
  apply masked_smooth hp
  intro y hy
  have hd : (y.1.1-y.2.1)^2+(y.1.2-y.2.2)^2 ≠ 0 := hy.2.2.ne'
  apply ContDiffAt.contDiffWithinAt
  unfold flatPair
  fun_prop (disch := exact hd)
end Dust.Spectral
