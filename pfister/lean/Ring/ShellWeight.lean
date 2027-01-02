import Ring.SpatialAlgebra
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped BoundedContinuousFunction ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 200000
variable {s : ℝ}

theorem dilation_weight (hs : 0 ≤ s) (c : ℝ) (hc : 0 < c) (x : Domain) :
    weight s x ≤ (1+c^2)^(s/2) * weight s (c⁻¹ • x) := by
  unfold weight
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have he : c * ‖c⁻¹ • x‖ = ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_inv_cancel_left₀ hc.ne']
  nlinarith [congrArg (fun t : ℝ => t^2) he, sq_nonneg ‖c⁻¹ • x‖]

theorem dilation_mem (hs : 0 ≤ s) (c : ℝ) (hc : 0 < c) {a : Domain → ℂ}
    (hm : Integrable (fun p : Domain => a (c⁻¹ • p)))
    (ha : MemLp (fun p : Domain => weight s (c⁻¹ • p) • a (c⁻¹ • p)) 2 volume) :
    MemLp (fun p : Domain => weight s p • ((c⁻¹ ^ 3 : ℝ) • a (c⁻¹ • p))) 2 volume := by
  let C : ℝ := (1+c^2)^(s/2) * (c⁻¹ ^ 3)
  have h1 := hm.aestronglyMeasurable.const_smul (c⁻¹ ^ 3 : ℝ)
  have h2 := (weight_measurable s).aestronglyMeasurable.smul h1
  refine (ha.const_smul C).mono h2 ?_
  filter_upwards with p
  change ‖weight s p • ((c⁻¹ ^ 3 : ℝ) • a (c⁻¹ • p))‖ ≤
    ‖C • (weight s (c⁻¹ • p) • a (c⁻¹ • p))‖
  simp only [norm_smul,Real.norm_of_nonneg (weight_pos s _).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ c⁻¹ ^ 3),
    Real.norm_of_nonneg (show 0 ≤ C by unfold C; positivity)]
  calc
    _ ≤ ((1+c^2)^(s/2) * weight s (c⁻¹ • p)) * (c⁻¹ ^ 3 * ‖a (c⁻¹ • p)‖) :=
      mul_le_mul_of_nonneg_right (dilation_weight hs c hc p) (by positivity)
    _ = _ := by unfold C; ring

end Dust.Spectral.Spatial
