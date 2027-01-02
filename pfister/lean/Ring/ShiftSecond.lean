import Ring.ShiftDirection
noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
variable {r : ℝ}

theorem shift_denominator (χ : ShiftCut r) :
    ∀ᶠ w in 𝓝 (0 : Space), ∀ x, 1 + fderiv ℝ χ.val x w ≠ 0 := by
  have hc : HasCompactSupport χ.val := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) 2)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (space_norm_le_radial x).trans (le_of_not_gt fun h => hx (χ.outer x h.le))
  have hh := hc.fderiv ℝ
  obtain ⟨M,hM⟩ := hh.exists_bound_of_continuousOn
    (χ.hd.continuous_fderiv (by simp)).continuousOn
  have hz : |M| * ‖(0:Space)‖ < 1 := by simp
  filter_upwards [(continuous_const.mul continuous_norm).continuousAt.eventually
    (gt_mem_nhds hz)] with w hw
  intro x
  have hb : ‖fderiv ℝ χ.val x‖ ≤ |M| := by
    by_cases h : x ∈ tsupport (fderiv ℝ χ.val)
    · exact (hM x h).trans (le_abs_self M)
    rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact abs_nonneg _
  have h := ((fderiv ℝ χ.val x).le_of_opNorm_le hb w).trans_lt hw
  rw [Real.norm_eq_abs,abs_lt] at h
  linarith

theorem shift_second_eq (χ : ShiftCut r) {w : Space}
    (hn : ∀ x, 1 + fderiv ℝ χ.val x w ≠ 0) (i j : Index) {f : Space → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Space) :
    shiftPartial χ w i (shiftPartial χ w j (f ∘ shiftPoint χ w)) x =
      partialD i (partialD j f) (shiftPoint χ w x) := by
  have hj : shiftPartial χ w j (f ∘ shiftPoint χ w) = partialD j f ∘ shiftPoint χ w :=
    funext fun q => shift_partial_eq χ w j (hf.differentiable (by norm_num)) q (hn q)
  have hc : ContDiff ℝ 1 (partialD j f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  rw [hj,shift_partial_eq χ w i (hc.differentiable one_ne_zero) x (hn x)]

end Dust.Spectral.Spatial
