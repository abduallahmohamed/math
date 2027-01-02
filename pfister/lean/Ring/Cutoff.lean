import Ring.Density
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
namespace Dust.Finite

/-- The transition lies strictly between the two prescribed circles, so
the derivative vanishes even at the endpoints of the closed annulus. -/
def diskCutoff (p : XY) : ℝ := smoothTransition ((8 - (p.1^2+p.2^2))/3)

theorem diskCutoff_smooth : ContDiff ℝ ∞ diskCutoff := by
  unfold diskCutoff
  exact smoothTransition.contDiff.comp (f := fun p : XY => (8 - (p.1^2+p.2^2))/3) (by fun_prop)

theorem diskCutoff_bounds (p : XY) : 0 ≤ diskCutoff p ∧ diskCutoff p ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

private theorem diskCutoff_outer {p : XY} (h : 8 ≤ p.1^2+p.2^2) : diskCutoff p = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem diskCutoff_one {p : XY} (h : p.1^2+p.2^2 ≤ 4) : diskCutoff p = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem diskCutoff_zero {p : XY} (h : 9 ≤ p.1^2+p.2^2) : diskCutoff p = 0 :=
  diskCutoff_outer (by linarith)

theorem diskCutoff_deriv_zero {p : XY} (h : p.1^2+p.2^2 ≤ 4 ∨ 9 ≤ p.1^2+p.2^2) :
    fderiv ℝ diskCutoff p = 0 := by
  have hc : Continuous (fun q : XY => q.1^2+q.2^2) := by fun_prop
  rcases h with h|h
  · have he : diskCutoff =ᶠ[𝓝 p] (fun _ => (1:ℝ)) := by
      filter_upwards [hc.continuousAt.eventually
        (gt_mem_nhds (show p.1^2+p.2^2 < 5 by linarith))] with q hq
      exact smoothTransition.one_of_one_le (by linarith)
    simp [he.fderiv_eq (𝕜 := ℝ)]
  · have he : diskCutoff =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
      filter_upwards [hc.continuousAt.eventually
        (lt_mem_nhds (show 8 < p.1^2+p.2^2 by linarith))] with q hq
      exact diskCutoff_outer hq.le
    simp [he.fderiv_eq (𝕜 := ℝ)]

theorem diskCutoff_compact : HasCompactSupport diskCutoff := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : XY) 3)
  intro p hp
  have h : p.1^2+p.2^2 < 9 := lt_of_not_ge (fun h => hp (diskCutoff_zero h))
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor <;> nlinarith [sq_abs p.1,sq_abs p.2,sq_nonneg p.1,sq_nonneg p.2]

end Dust.Finite
#print axioms Dust.Finite.diskCutoff_compact
#print axioms Dust.Finite.diskCutoff_deriv_zero
#print axioms Dust.Finite.diskCutoff_smooth
