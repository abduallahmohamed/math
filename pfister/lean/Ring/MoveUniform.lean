import Ring.MovingKernel
import Ring.MoveDecay

open Filter Topology
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For changes fixing the origin, the density bound is uniform in both the
deformation and the source amplitude. -/
theorem moving_uniform (L : SpaceChange E) (h0 : ∀ v, L.u v 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (0:E), ∀ (b : spatialAmp) (y : Space),
      |movingDensity L v b y| ≤ C * ‖b‖ * massWeight y := by
  refine ⟨3^4, by positivity, ?_⟩
  have ht : ∀ᶠ v in 𝓝 (0:E), L.cost * ‖v‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [ht, moved_regular L, movingDensity_apply L] with v hv hr he
  intro b y
  obtain ⟨p,rfl⟩ := hr.1.surjective y
  have hw := moved_weight_bound L hv p
  rw [h0, norm_zero, mul_zero, add_zero] at hw
  rw [he, abs_mul, abs_of_nonneg (massWeight_nn p), mul_comm (massWeight p),
    mul_comm ((3:ℝ)^4) ‖b‖, mul_assoc]
  exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact b.norm_coe_le_norm p)
    hw (massWeight_nn p) (norm_nonneg _)

end Dust.Spectral
