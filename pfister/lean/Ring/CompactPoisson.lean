import Ring.PoissonRecover
import Mathlib.Analysis.Calculus.ContDiff.Convolution
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

open scoped ContDiff
lemma grav_local : LocallyIntegrable gravKernel volume := by
  have hs := (local_singular 1 (by decide)).integrable_indicator measurableSet_ball
  rw [locallyIntegrable_iff]
  intro s h
  refine (hs.integrableOn.add (integrableOn_const (C:=(1:ℝ)) h.measure_lt_top.ne)).mono'
    (radial_cont.measurable.inv.aestronglyMeasurable) (Eventually.of_forall ?_)
  intro z
  change ‖(radial z)⁻¹‖ ≤ _ + (1:ℝ)
  have hr := radius_nn z
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases he : 1 ≤ radial z
  · apply (inv_le_one_of_one_le₀ he).trans
    apply le_add_of_nonneg_left
    apply indicator_nonneg
    intro x _
    positivity
  have hz : z ∈ Metric.ball (0 : Space) 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (space_norm_le_radial z).trans_lt (lt_of_not_ge he)
  rw [indicator_of_mem hz,pow_one]
  apply le_add_of_le_of_nonneg _ zero_le_one
  by_cases h0 : z = 0
  · simp [h0,radial,radiusSq,Dust.xy]
  exact inv_anti₀ (norm_pos_iff.mpr h0) (space_norm_le_radial _)

lemma compact_potential (hd : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) :
    ContDiff ℝ ∞ (rawPotential b) := by
  have h := hs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hd grav_local
  have he : rawPotential b = MeasureTheory.convolution b gravKernel
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x
    unfold rawPotential MeasureTheory.convolution
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm _ _
  rw [he]
  exact h

lemma compact_decay (hd : Continuous b) (hs : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |b y| ≤ C * massWeight y := by
  have hm : Continuous (fun x => b x * (1 + radial x)^4) :=
    hd.mul ((continuous_const.add radial_cont).pow 4)
  obtain ⟨A,hA⟩ := hs.isCompact.exists_bound_of_continuousOn hm.continuousOn
  refine ⟨max A 0,le_max_right _ _,fun y => ?_⟩
  have hy := radius_nn y
  unfold massWeight
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  by_cases h : y ∈ tsupport b
  · have ht := hA y h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ (1 + radial y)^4 by positivity)] at ht
    exact ht.trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport h,abs_zero,zero_mul]
  exact le_max_right _ _

end Dust.Spectral
