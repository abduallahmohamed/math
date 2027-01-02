import Ring.CoreProfile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Real Filter Topology
open scoped ContDiff
namespace Dust.Clock.Profile

variable {w : ℝ → ℝ} (h : Profile w) (hw : ContDiff ℝ ∞ w)
include h hw

theorem smooth_mass : ContDiff ℝ ∞ (mass w) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (h.mass_deriv r).differentiableAt, ?_⟩
  have hd : deriv (mass w) = fun r => r * (2*π*w r) := funext fun r => (h.mass_deriv r).deriv
  rw [hd]
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A flat core removes the singularity of the radial formula at the origin. -/
theorem smooth_p_norm : ContDiff ℝ ∞ (fun x : E => p w ‖x‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := π*w 0)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:E) (show (0:ℝ)<1/3 by norm_num)] with y hy
    exact h.p_core (norm_nonneg y) (mem_ball_zero_iff.mp hy).le
  have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hnz : ‖x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  apply (((h.smooth_mass hw).contDiffAt.comp x hn).div (hn.pow 2) hnz).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne (show id x ≠ 0 from hx)] with y hy
  exact ite_eq_right (norm_ne_zero_iff.mpr hy)

theorem smooth_p : ContDiff ℝ ∞ (fun r : ℝ => p w |r|) := by
  simpa only [Real.norm_eq_abs] using h.smooth_p_norm (E := ℝ) hw

theorem smooth_weight_norm : ContDiff ℝ ∞ (fun x : E => w ‖x‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := w 0)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:E) (show (0:ℝ)<1/3 by norm_num)] with y hy
    exact h.core _ ⟨norm_nonneg y, (mem_ball_zero_iff.mp hy).le⟩
  exact hw.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

theorem smooth_rate_norm : ContDiff ℝ ∞ (fun x : E => √(p w ‖x‖)) := by
  apply (h.smooth_p_norm hw).sqrt
  intro x
  by_cases hx : x = 0
  · subst x
    rw [norm_zero, h.p_core le_rfl (by norm_num)]
    exact (mul_pos pi_pos (h.pos 0 (by constructor <;> norm_num))).ne'
  exact (h.p_pos (norm_pos_iff.mpr hx)).ne'

end Dust.Clock.Profile
#print axioms Dust.Clock.Profile.smooth_p
#print axioms Dust.Clock.Profile.smooth_p_norm
#print axioms Dust.Clock.Profile.smooth_weight_norm
#print axioms Dust.Clock.Profile.smooth_rate_norm
