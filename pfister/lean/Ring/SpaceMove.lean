import Ring.SpaceChange
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem space_det_add_pos (A : Space →L[ℝ] Space) (ha : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ Space + A).det := by
  let L := fun t : ℝ => ContinuousLinearMap.id ℝ Space + t • A
  have hc : Continuous (fun t => (L t).det) :=
    ContinuousLinearMap.continuous_det.comp (show Continuous L by unfold L; fun_prop)
  by_contra! h
  have h1 : (L 1).det ≤ 0 := by simpa [L] using h
  have h0 : 0 ≤ (L 0).det := by
    simp only [L, zero_smul, add_zero]
    change 0 ≤ LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space)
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

theorem moved_regular (L : SpaceChange E) : ∀ᶠ v in 𝓝 (0:E),
    Function.Bijective (movedPoint L v) ∧ ∀ x, 0 < (fderiv ℝ (movedPoint L v) x).det := by
  have ht : ∀ᶠ v in 𝓝 (0:E), L.cost * ‖v‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [ht] with v hv
  let k : NNReal := ⟨L.cost * ‖v‖,mul_nonneg L.nonneg (norm_nonneg _)⟩
  have hk : k < 1 := NNReal.coe_lt_coe.mp hv
  have hu : LipschitzWith k (L.u v) := change_lip L v
  have hl : AntilipschitzWith (1-k)⁻¹ (movedPoint L v) := by
    have h := AntilipschitzWith.id.add_lipschitzWith hu (by simpa only [inv_one] using hk)
    simp only [inv_one, id_eq] at h
    exact h
  refine ⟨⟨hl.injective,?_⟩,?_⟩
  · intro y
    have hc : ContractingWith k (fun p => y - L.u v p) := by
      refine ⟨hk, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
      rw [dist_sub_left]
      exact hu.dist_le_mul p q
    refine ⟨ContractingWith.fixedPoint _ hc, ?_⟩
    exact (sub_eq_iff_eq_add.mp hc.fixedPoint_isFixedPt).symm
  · intro x
    rw [moved_jac]
    exact space_det_add_pos _ ((L.bound v x).trans_lt hv)

theorem moved_integral (L : SpaceChange E) : ∀ᶠ v in 𝓝 (0:E), ∀ f : Space → ℝ,
    (∫ y, f y) = ∫ y, (fderiv ℝ (movedPoint L v) y).det * f (movedPoint L v y) := by
  filter_upwards [moved_regular L] with v hv
  intro f
  have hd : Differentiable ℝ (movedPoint L v) :=
    differentiable_id.add ((L.smooth v).differentiable one_ne_zero)
  have ha : ∀ p ∈ (univ : Set Space), HasFDerivWithinAt (movedPoint L v)
      (fderiv ℝ (movedPoint L v) p) univ p :=
    fun p _ => (hd p).hasFDerivAt.hasFDerivWithinAt
  have hm := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    ha hv.1.injective.injOn f
  simpa only [image_univ,hv.1.surjective.range_eq,setIntegral_univ,smul_eq_mul,
    abs_of_pos (hv.2 _)] using hm

end Dust.Spectral
