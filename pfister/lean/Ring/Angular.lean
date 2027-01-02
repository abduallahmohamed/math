import Ring.Thin
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Dust.Finite

theorem angular_limit {s x z C : ℝ}
    (hd : 0 < x^2+z^2) (hC : 0 ≤ C)
    {G : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (meas : ∀ ε, Measurable (G ε))
    (bound : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, 0 < sep ε (1+ε*s) x z t →
      ‖G ε t‖ ≤ C * π * ε / sep ε (1+ε*s) x z t)
    (lim : ∀ t : ℝ, Tendsto (fun ε => ε * G ε (ε*t)) (𝓝[>] (0:ℝ)) (𝓝 (g t))) :
    Tendsto (fun ε => ∫ t in Ioc (0:ℝ) 1, G ε t) (𝓝[>] (0:ℝ)) (𝓝 (∫ t in Ioi (0:ℝ), g t)) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let F := fun ε t => ε * (Ioc (0:ℝ) 1).indicator (G ε) (ε*t)
  refine Tendsto.congr' (f₁ := fun ε => ∫ t in Ioi (0:ℝ), F ε t) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    unfold F
    rw [integral_const_mul, ← smul_eq_mul, integral_comp_mul_left_Ioi' _ 0 he,
      mul_zero, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := F) _ ?_ ?_ ((major_int (x^2+z^2)).const_mul C).integrableOn ?_
  · apply Eventually.of_forall
    intro ε
    apply Measurable.aestronglyMeasurable
    exact measurable_const.mul (((meas ε).indicator measurableSet_Ioc).comp
      (measurable_const.mul measurable_id))
  · filter_upwards [self_mem_nhdsWithin, bound, radii_eventually s x] with ε hε hb hr
    have he : 0 < ε := hε
    obtain ⟨hS,hR⟩ := hr
    apply ae_of_all
    intro t
    change ‖F ε t‖ ≤ C * major (x^2+z^2) t
    have hm := lt_min hd zero_lt_one
    unfold F
    by_cases ht : ε*t ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem ht, norm_mul, Real.norm_of_nonneg he.le]
      have hc : (ε*t)^2 ≤ chord (ε*t) :=
        pow_le_pow_left₀ ht.1.le (le_sin_mul ht.1.le ht.2) 2
      have hp : 1 ≤ 4*(1+ε*s)*(1+ε*s+ε*x) := by
        linarith only [mul_le_mul hS hR (by norm_num) (by linarith)]
      have hsep : ε^2 * (min (x^2+z^2) 1 * (1+t^2)) ≤ sep ε (1+ε*s) x z (ε*t) := by
        unfold sep
        linarith only [mul_le_mul_of_nonneg_left (min_le_left (x^2+z^2) 1) (sq_nonneg ε),
          mul_le_mul_of_nonneg_left (min_le_right (x^2+z^2) 1) (sq_nonneg (ε*t)),
          hc, mul_le_mul_of_nonneg_right hp ((sq_nonneg _).trans hc)]
      have pos := lt_of_lt_of_le (by positivity) hsep
      apply (mul_le_mul_of_nonneg_left (hb _ ht pos) he.le).trans
      unfold major
      rw [← mul_div_assoc, ← div_eq_mul_inv, div_div, ← mul_div_assoc]
      rw [div_le_div_iff₀ pos (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsep (mul_nonneg hC pi_pos.le)]
    · rw [indicator_of_notMem ht, mul_zero, norm_zero]
      unfold major
      positivity
  
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply (lim t).congr'
    filter_upwards [self_mem_nhdsWithin,
      (hi.mul_const t).eventually (gt_mem_nhds (show 0*t < 1 by simp))] with ε he hε
    have hmem : ε*t ∈ Ioc (0:ℝ) 1 := ⟨mul_pos he ht, hε.le⟩
    simp only [F, indicator_of_mem hmem]
end Dust.Finite
#print axioms Dust.Finite.angular_limit
