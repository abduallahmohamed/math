import Ring.LimitPoisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Real
namespace Dust.Spectral

/-- Rotating the initial point translates a full period of the orbit integral.
Periodicity alone suffices, including for the totalized integral. -/
theorem angle_invariant {f : Space → ℝ} (θ : ℝ) (x : Space) :
    (∫ t in Ioc (-1:ℝ) 1, f (spin (π*t) (spin θ x))) =
      ∫ t in Ioc (-1:ℝ) 1, f (spin (π*t) x) := by
  let g := fun t : ℝ => f (spin (π*t) x)
  have hp : Function.Periodic g 2 := by
    intro t
    unfold g
    rw [mul_add, mul_comm π 2]
    simp only [spin, rotation, cos_add_two_pi, sin_add_two_pi]
  have hs : (fun t => f (spin (π*t) (spin θ x))) = (fun t => g (t + θ/π)) := by
    funext t
    unfold g
    rw [mul_add, mul_div_cancel₀ _ pi_ne_zero]
    apply congrArg f
    funext i
    fin_cases i <;> simp [spin, rotation, Dust.xy, cos_add, sin_add] <;> ring
  have h := hp.intervalIntegral_add_eq (-1 + θ/π) (-1)
  rw [show -1 + θ/π + 2 = 1 + θ/π by ring, show (-1:ℝ) + 2 = 1 by norm_num] at h
  have hl : (-1:ℝ) ≤ 1 := by norm_num
  rw [hs, ← intervalIntegral.integral_of_le hl, ← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_add_right g]
  exact h

end Dust.Spectral
