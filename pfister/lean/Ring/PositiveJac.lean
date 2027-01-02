import Ring.Density

noncomputable section
namespace Dust.Finite

/-- A small change of the identity preserves orientation along the whole straight path. -/
theorem det_add_pos (A : XY →L[ℝ] XY) (ha : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ XY + A).det := by
  let L := fun t : ℝ => ContinuousLinearMap.id ℝ XY + t • A
  have hc : Continuous (fun t => (L t).det) :=
    ContinuousLinearMap.continuous_det.comp (show Continuous L by unfold L; fun_prop)
  by_contra! h
  have h1 : (L 1).det ≤ 0 := by simpa [L] using h
  have h0 : 0 ≤ (L 0).det := by
    simp only [L, zero_smul, add_zero]
    change 0 ≤ LinearMap.det (LinearMap.id : XY →ₗ[ℝ] XY)
    simp
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((L 1).det) ((L 0).det) from ⟨h1,h0⟩)
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change v + t • A v = 0 at hv
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have heq : ‖v‖ = t * ‖A v‖ := by
    calc
      _ = ‖-(t • A v)‖ := congrArg norm (eq_neg_of_add_eq_zero_left hv)
      _ = _ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
  have hlt : ‖A v‖ < ‖v‖ :=
    (A.le_opNorm v).trans_lt (by simpa using mul_lt_mul_of_pos_right ha hp)
  exact (not_lt_of_ge (heq.trans_le (mul_le_of_le_one_left (norm_nonneg _) ht.2))) hlt

end Dust.Finite
#print axioms Dust.Finite.det_add_pos
