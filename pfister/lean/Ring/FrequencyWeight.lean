import Ring.SobolevCoords

noncomputable section
namespace Dust.Spectral

def weight (s : ℝ) (p : Plane) := (1 + ‖p‖ ^ 2) ^ (s/2)

theorem weight_pos (s : ℝ) (p : Plane) : 0 < weight s p := by
  unfold weight
  positivity

theorem weight_measurable (s : ℝ) : Measurable (weight s) := by
  unfold weight
  fun_prop

theorem weight_add {s : ℝ} (hs : 0 ≤ s) (x y : Plane) :
    weight s x ≤ (4:ℝ)^(s/2) * (weight s y + weight s (x-y)) := by
  have ht : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by simpa using norm_add_le y (x-y)
  have h (p : Plane) (hp : ‖x‖ ≤ 2*‖p‖) :
      weight s x ≤ (4:ℝ)^(s/2) * weight s p := by
    unfold weight
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    nlinarith [sq_le_sq₀ (norm_nonneg x) (show 0 ≤ 2*‖p‖ by positivity) |>.mpr hp]
  rcases le_total ‖x-y‖ ‖y‖ with hle|hle
  · exact (h y (by linarith)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (weight_pos s (x-y)).le) (by positivity))
  · exact (h (x-y) (by linarith)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (weight_pos s y).le) (by positivity))

end Dust.Spectral
#print axioms Dust.Spectral.weight_add
