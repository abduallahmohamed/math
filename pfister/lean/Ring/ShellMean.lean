import Mathlib.Analysis.Complex.MeanValue

open Real Metric

namespace Dust.Clock

/-- Inside a shell, inversion of the unit circle gives a holomorphic integrand
vanishing at the origin. Outside it the kernel already is holomorphic. -/
theorem shell_mean (z : ℂ) {r : ℝ} (hr : 0 < r) (hne : ‖z‖ ≠ r) :
    (∫ θ in (-Real.pi)..Real.pi, (z - circleMap 0 r θ)⁻¹) =
      if r < ‖z‖ then ↑(2*Real.pi) * z⁻¹ else 0 := by
  let f : ℂ → ℂ := fun w => (z - w)⁻¹
  have hav : circleAverage f 0 r = if r < ‖z‖ then z⁻¹ else 0 := by
    split_ifs with h
    · have hd : DifferentiableOn ℂ f (closedBall 0 |r|) := by
        intro w hw
        simp only [mem_closedBall, dist_zero_right, abs_of_pos hr] at hw
        have hn : z - w ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm (hw.trans_lt h).ne')
        exact ((differentiableAt_const z).sub differentiableAt_id).inv hn |>.differentiableWithinAt
      simpa [f] using (hd.diffContOnCl_ball (Set.Subset.refl _)).circleAverage
    · have hz : ‖z‖ < r := lt_of_le_of_ne (le_of_not_gt h) hne
      let g : ℂ → ℂ := fun w => w / (z * w - r)
      have hd : DifferentiableOn ℂ g (closedBall 0 |(1 : ℝ)|) := by
        intro w hw
        simp only [mem_closedBall, dist_zero_right, abs_one] at hw
        have hn : z * w - r ≠ 0 := by
          apply sub_ne_zero.mpr
          apply ne_of_apply_ne norm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
          exact ((mul_le_of_le_one_right (norm_nonneg z) hw).trans_lt hz).ne
        exact (differentiableAt_id.div
          (((differentiableAt_const z).mul differentiableAt_id).sub
            (differentiableAt_const (r : ℂ))) hn).differentiableWithinAt
      rw [circleAverage_eq_circleAverage_zero_one, ← circleAverage_zero_one_congr_inv]
      calc
        _ = circleAverage g 0 1 := by
          apply circleAverage_congr_sphere
          intro w hw
          simp only [mem_sphere, dist_zero_right, abs_one] at hw
          have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by simp [hw])
          simp only [f, g, add_zero]
          rw [← div_eq_mul_inv, ← mul_div_cancel_right₀ z hw0, ← sub_div, inv_div]
          rw [mul_div_cancel_right₀ z hw0]
        _ = 0 := by simpa [g] using (hd.diffContOnCl_ball (Set.Subset.refl _)).circleAverage
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ)),
    zero_add, show 2 * π + -π = π by ring] at hav
  have hmul := congrArg (fun v : ℂ => (2 * π) • v) hav
  rw [smul_inv_smul₀ (by positivity : (2 : ℝ) * π ≠ 0)] at hmul
  simpa only [f, apply_ite, Complex.real_smul, mul_zero] using hmul

end Dust.Clock
