import Ring.Current

/-! Remove the inner boundary of a polar annulus. The two integrations
use only boundedness after the radial Jacobian is included. -/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Dust.Finite

theorem weak_limit {F G D : Scalar} {L C k : ℝ} (hL : 0<L) (hC : 0≤C)
    (hc : ContinuousOn (Function.uncurry (bulk D)) (Ioc 0 L ×ˢ Icc 0 (2*π)))
    (hf : ContinuousOn (Function.uncurry (flux F G)) (Ioc 0 L ×ˢ Icc 0 (2*π)))
    (hb : ∀ r ∈ Ioc 0 L, ∀ t ∈ Icc 0 (2*π), ‖bulk D r t‖ ≤ C)
    (hg : ∀ r ∈ Ioc 0 L, ∀ t ∈ Icc 0 (2*π), ‖flux F G r t‖ ≤ C)
    (hk : ∀ t : ℝ, Tendsto (fun r => flux F G r t) (𝓝[>] 0) (𝓝 k))
    (ha : ∀ d, 0<d → d<L →
      (∫ r in Ioc d L, ∫ t in Ioc 0 (2*π), bulk D r t) = -(∫ t in Ioc 0 (2*π), flux F G d t)) :
    (∫ r in Ioc 0 L, ∫ t in Ioc 0 (2*π), bulk D r t) = -(2*π*k) := by
  have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 L := by
    filter_upwards [self_mem_nhdsWithin, hi.eventually (gt_mem_nhds hL)] with d hd hd'
    exact ⟨hd,hd'⟩
  have hflux : Tendsto (fun d => ∫ t in Ioc 0 (2*π), flux F G d t)
      (𝓝[>] (0:ℝ)) (𝓝 (2*π*k)) := by
    have he : 2*π*k = ∫ _ in Ioc (0:ℝ) (2*π), k := by
      rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left (by positivity), smul_eq_mul]
    rw [he]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |C|) ?_ ?_
      (integrableOn_const measure_Ioc_lt_top.ne) (Eventually.of_forall hk)
    · filter_upwards [hr] with d hd
      have h : ContinuousOn (flux F G d) (Icc 0 (2*π)) :=
        hf.comp (f := fun t => (d,t)) (by fun_prop) (fun _ ht => ⟨Ioo_subset_Ioc_self hd,ht⟩)
      exact (h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hr] with d hd
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [abs_of_nonneg hC]
      exact hg d (Ioo_subset_Ioc_self hd) t (Ioc_subset_Icc_self ht)
  let f (r : ℝ) := ∫ t in Ioc 0 (2*π), bulk D r t
  have hint : IntegrableOn f (Ioc 0 L) := by
    have h : Integrable (Function.uncurry (bulk D))
        ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 (2*π)))) := by
      rw [Measure.prod_restrict]
      have hs := measurableSet_Ioc (a := (0:ℝ)) (b := L) |>.prod
        (measurableSet_Ioc (a := (0:ℝ)) (b := 2*π))
      refine IntegrableOn.of_bound ?_ ((hc.mono (prod_mono Subset.rfl
        Ioc_subset_Icc_self)).aestronglyMeasurable hs) C ?_
      · rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
      · filter_upwards [ae_restrict_mem hs] with p hp
        exact hb p.1 hp.1 p.2 (Ioc_subset_Icc_self hp.2)
    exact h.integral_prod_left
  have hbulk : Tendsto (fun d => ∫ r in Ioc 0 L, (Ioc d L).indicator f r)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ r in Ioc 0 L, f r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖f r‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun _ => hint.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hrr
      apply tendsto_const_nhds.congr'
      filter_upwards [hi.eventually (gt_mem_nhds hrr.1)] with d hd
      exact (indicator_of_mem (show r ∈ Ioc d L from ⟨hd,hrr.2⟩) f).symm
  apply tendsto_nhds_unique hbulk
  apply hflux.neg.congr'
  filter_upwards [hr] with d hd
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc, max_eq_left hd.1.le, min_self]
  exact (ha d hd.1 hd.2).symm

end Dust.Finite
#print axioms Dust.Finite.weak_limit
