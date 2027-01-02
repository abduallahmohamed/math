import Ring.RadialDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

open MeasureTheory
namespace Dust.Spectral

/-- The potential and gradient singularities are integrable in three dimensions. -/
theorem local_singular (n : ℕ) (hn : n ≤ 2) :
    IntegrableOn (fun z : Dust.Space => ‖z‖⁻¹ ^ n) (Metric.ball 0 1) := by
  have hd : Module.finrank ℝ Dust.Space = 3 := by simp [Dust.Space]
  refine integrableOn_ball_of_norm_le_rpow (C:=1) (α:=(n:ℝ))
    (by rw [hd]; norm_num) ?_ (Filter.Eventually.of_forall ?_) ?_
  · rw [hd]
    exact_mod_cast (show n < 3 from Nat.lt_succ_of_le hn)
  · intro x
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, one_mul, inv_pow,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · exact (by fun_prop : Measurable (fun z : Dust.Space => ‖z‖⁻¹ ^ n)).aestronglyMeasurable

end Dust.Spectral
