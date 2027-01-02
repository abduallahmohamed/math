import Ring.NewtonMajorant
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Filter Set
namespace Dust.Spectral

/-- Absolute integrability at each field point, including points inside the source. -/
theorem newton_finite {n : ℕ} {K b : Space → ℝ} {C : ℝ} (hn : n ≤ 2) (hc : 0 ≤ C)
    (mk : Measurable K) (mb : Measurable b)
    (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (x : Space) : Integrable (fun y => K (x-y) * b y) := by
  have hs := (local_singular n hn).integrable_indicator measurableSet_ball
  have ht := (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hs
  have hw : Integrable massWeight := radial_decay
  refine ((ht.add hw).const_mul C).mono' ?_ (Eventually.of_forall ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  intro y
  simp only [Real.norm_eq_abs,abs_mul,Pi.add_apply,Function.comp_apply]
  have hm := massWeight_nn y
  have hr := radius_nn (x-y)
  refine (mul_le_mul (hk (x-y)) (hb y) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  by_cases h : 1 ≤ radial (x-y)
  · have hi : (radial (x-y))⁻¹ ^ n ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)
    apply (mul_le_of_le_one_left hm hi).trans
    apply le_add_of_nonneg_left
    apply indicator_nonneg
    intro z _
    positivity
  have hy : x-y ∈ Metric.ball (0 : Space) 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (space_norm_le_radial _).trans_lt (lt_of_not_ge h)
  rw [indicator_of_mem hy]
  have h₁ : massWeight y ≤ 1 := by
    have := radius_nn y
    unfold massWeight
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have h₂ : (radial (x-y))⁻¹ ≤ ‖x-y‖⁻¹ := by
    by_cases hz : x-y = 0
    · rw [hz]; simp [radial,radiusSq,Dust.xy]
    exact inv_anti₀ (norm_pos_iff.mpr hz) (space_norm_le_radial _)
  exact (mul_le_of_le_one_right (by positivity) h₁).trans
    ((pow_le_pow_left₀ (by positivity) h₂ n).trans (le_add_of_nonneg_right hm))

end Dust.Spectral
