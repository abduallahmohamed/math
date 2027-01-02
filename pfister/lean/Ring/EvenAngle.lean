import Ring.LimitPoisson
noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {ε t : ℝ} {W : XY → XY}

lemma even_angle {f : ℝ → ℝ} (he : ∀ t, f (-t) = f t) :
    (∫ t in Ioc (-1:ℝ) 1, f t) = 2 * (∫ t in Ioc (0:ℝ) 1, f t) := by
  by_cases h : IntegrableOn f (Ioc 0 1)
  · have hp := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h
    have hn := (IntervalIntegrable.iff_comp_neg (by simp)).mp hp
    simp only [he,neg_zero] at hn
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hn.symm hp]
    have heq := intervalIntegral.integral_comp_neg (a:=0) (b:=1) f
    simp only [he,neg_zero] at heq
    rw [← heq,two_mul]
  · have hn : ¬ IntegrableOn f (Ioc (-1) 1) := fun hi =>
      h (hi.mono_set (Ioc_subset_Ioc_left (by norm_num)))
    rw [integral_undef hn,integral_undef h,mul_zero]

lemma component_even (e S a b x z t : ℝ) :
    component e S a b x z (-t) = component e S a b x z t := by
  simp [component,sep,chord]

end Dust.Spectral
