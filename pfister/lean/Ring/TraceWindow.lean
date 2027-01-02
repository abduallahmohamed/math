import Ring.TraceCylinder

noncomputable section
open scoped ContDiff
namespace Dust.Spectral.Spatial

/-- The transition bands are separated from the axis and from radius four. -/
theorem trace_window :
    ∃ χ : Cut {p : Space | 0 < cylR p ∧ radial p < 4},
      ∀ p, 1/2 ≤ cylR p → radial p ≤ 2 → χ.val p = 1 := by
  let R := fun p : Space => p 0 ^ 2 + p 1 ^ 2
  let S := fun p : Space => R p + p 2 ^ 2
  let χ := fun p => Real.smoothTransition (8 * R p - 1) * Real.smoothTransition (5 - S p)
  have hR : ContDiff ℝ ∞ R := by unfold R; fun_prop
  have hS : ContDiff ℝ ∞ S := hR.add (by fun_prop)
  have hd : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hR).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub hS))
  have hs : tsupport χ ⊆ {p | 1/8 ≤ R p ∧ S p ≤ 5} := by
    apply closure_minimal _ ((isClosed_le continuous_const hR.continuous).inter
      (isClosed_le hS.continuous continuous_const))
    intro p hp
    change 1/8 ≤ R p ∧ S p ≤ 5
    constructor
    · apply le_of_not_gt
      intro h
      exact hp (by unfold χ; rw [Real.smoothTransition.zero_of_nonpos
        (by linarith : 8 * R p - 1 ≤ 0),zero_mul])
    · apply le_of_not_gt
      intro h
      exact hp (by unfold χ; rw [Real.smoothTransition.zero_of_nonpos
        (by linarith : 5 - S p ≤ 0),mul_zero])
  have hu : tsupport χ ⊆ {p : Space | 0 < cylR p ∧ radial p < 4} := by
    intro p hp
    obtain ⟨ha,hb⟩ := hs hp
    change 0 < Real.sqrt (R p) ∧ Real.sqrt (S p) < 4
    exact ⟨Real.sqrt_pos.mpr (by linarith), (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
  have hc : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 4)
    intro p hp
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (space_norm_le_radial p).trans (hu (subset_tsupport _ hp)).2.le
  refine ⟨⟨χ,hd,hc,hu⟩,?_⟩
  intro p hp hq
  change (1:ℝ)/2 ≤ Real.sqrt (R p) at hp
  change Real.sqrt (S p) ≤ 2 at hq
  have h1 : (1/2 : ℝ)^2 ≤ R p := by
    have hn : 0 ≤ R p := by unfold R; positivity
    exact (pow_le_pow_left₀ (by norm_num) hp 2).trans_eq (Real.sq_sqrt hn)
  have h2 := (Real.sqrt_le_iff.mp hq).2
  change χ p = 1
  unfold χ
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8 * R p - 1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 5 - S p),one_mul]

end Dust.Spectral.Spatial
