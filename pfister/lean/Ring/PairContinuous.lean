import Ring.MovingPair

noncomputable section
open MeasureTheory Filter Topology
namespace Dust.Spectral

private lemma shift_mass_local {x y : Space} (hy : radial y < radial x + 1) (z : Space) :
    massWeight (y-z) ≤ (2 + radial x)^4 * massWeight z := by
  have hx := radius_nn x
  have hz := radius_nn z
  have hr := radius_nn (y-z)
  have ht := radial_add_le (-(y-z)) y
  rw [radial_neg_eq,show -(y-z) + y = z by abel] at ht
  have hl : 1 + radial z ≤ (2 + radial x) * (1 + radial (y-z)) := by
    linarith [mul_nonneg (show 0 ≤ 1 + radial x by positivity) hr]
  unfold massWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  exact hl

private lemma pair_majorant (n : ℕ) (A : pairAmp) {x y : Space}
    (hy : radial y < radial x + 1) (z : Space) :
    ‖pairDensity n A y z‖ ≤ ((2 + radial x)^4 * ‖A‖) * nearWeight n z := by
  have hz := radius_nn z
  have hm := massWeight_nn (y-z)
  have hb : ‖pairValue A y z‖ ≤ ‖A‖ := by
    unfold pairValue
    split
    · simp
    · exact A.norm_coe_le_norm _
  rw [pairDensity,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (radial z)⁻¹ ^ n),abs_of_nonneg hm]
  calc
    _ ≤ (radial z)⁻¹ ^ n * ((2 + radial x)^4 * massWeight z) * ‖A‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (shift_mass_local hy z) (by positivity)) hb
        (norm_nonneg _) (by have := massWeight_nn z; positivity)
    _ = ((2 + radial x)^4 * ‖A‖) * (1 * massWeight z * (radial z)⁻¹ ^ n) := by ring
    _ ≤ _ := by
      have := massWeight_nn z
      unfold nearWeight
      gcongr
      exact one_le_pow₀ (by linarith)

private lemma pair_section_cont (n : ℕ) (A : pairAmp) (z : Space) :
    Continuous (fun y => pairDensity n A y z) := by
  have hv : Continuous (fun y => pairValue A y z) := by
    by_cases h : z = 0
    · simp only [pairValue,dite_eq_left h]
      exact continuous_const
    · simp only [pairValue,dite_eq_right h]
      exact A.continuous.comp (continuous_id.prodMk continuous_const)
  have hm : Continuous (fun y => massWeight (y-z)) :=
    (continuous_const.add (radial_cont.comp (continuous_id.sub continuous_const))).inv₀
      (fun y => by simpa using (show 1 + radial (y-z) ≠ 0 by have := radius_nn (y-z); positivity))
      |>.pow 4
  exact (continuous_const.mul hm).mul hv

/-- The singular factor depends on the separation alone. Locally in the
target point the translated weight admits a fixed integrable majorant. -/
theorem pairIntegral_cont {n : ℕ} (hn : n ≤ 2) (A : pairAmp)
    (hm : ∀ x, Measurable (pairDensity n A x)) : Continuous (pairIntegral n A) := by
  apply Continuous.mul ((continuous_const.add radial_cont).pow n)
  rw [continuous_iff_continuousAt]
  intro x
  refine continuousAt_of_dominated (F := pairDensity n A)
    (Eventually.of_forall fun y => (hm y).aestronglyMeasurable) ?_
    ((nearWeight_integrable hn).const_mul ((2 + radial x)^4 * ‖A‖))
    (Eventually.of_forall fun z => (pair_section_cont n A z).continuousAt)
  filter_upwards [radial_cont.continuousAt.eventually
    (gt_mem_nhds (show radial x < radial x + 1 by linarith))] with y hy
  exact Eventually.of_forall (pair_majorant n A hy)

end Dust.Spectral
