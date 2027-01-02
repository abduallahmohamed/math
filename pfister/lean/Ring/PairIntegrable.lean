import Ring.MovingPair
import Ring.NewtonUniform

noncomputable section
open MeasureTheory
namespace Dust.Spectral
set_option maxHeartbeats 850000

theorem pairValue_measurable (A : pairAmp) (x : Space) : Measurable (pairValue A x) := by
  apply measurable_of_measurable_on_compl_singleton (0 : Space)
  have he : {z : Space | z ≠ 0}.domRestrict (pairValue A x) =
      fun z : puncturedSpace => A (x,z) := by
    funext z
    exact dite_eq_right z.property
  rw [he]
  exact A.continuous.measurable.comp (measurable_const.prodMk measurable_id)

theorem pairValue_bound (A : pairAmp) (x z : Space) : |pairValue A x z| ≤ ‖A‖ := by
  by_cases hz : z = 0
  · simp [pairValue,hz]
  rw [pairValue,dite_eq_right hz,← Real.norm_eq_abs]
  exact A.norm_coe_le_norm _

private lemma weight_meas : Measurable massWeight :=
  (measurable_const.add radial_cont.measurable).inv.pow_const 4

theorem pairDensity_measurable (n : ℕ) (A : pairAmp) (x : Space) :
    Measurable (pairDensity n A x) :=
  ((radial_cont.measurable.inv.pow_const n).mul
    (weight_meas.comp (measurable_const.sub measurable_id))).mul (pairValue_measurable A x)

private lemma pair_estimates {n : ℕ} (hn : n ≤ 2) (A : pairAmp) (x : Space) :
    Integrable (pairDensity n A x) ∧ |pairIntegral n A x| ≤ kernelConstant n * ‖A‖ := by
  let K := fun z => (radial z)⁻¹ ^ n
  let b := fun y => massWeight y * pairValue A x (x-y)
  have mk : Measurable K := radial_cont.measurable.inv.pow_const n
  have mb : Measurable b := weight_meas.mul
    ((pairValue_measurable A x).comp (measurable_const.sub measurable_id))
  have hk (z : Space) : |K z| ≤ (radial z)⁻¹ ^ n := by
    exact (abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (radius_nn z)) n)).le
  have hb (y : Space) : |b y| ≤ ‖A‖ * massWeight y := by
    unfold b
    rw [abs_mul,abs_of_nonneg (massWeight_nn y),mul_comm]
    exact mul_le_mul_of_nonneg_right (pairValue_bound A x _) (massWeight_nn y)
  let f := fun y => K (x-y) * b y
  have he : pairDensity n A x = fun z => f (x-z) := by
    funext z
    simp [pairDensity,f,b,K,sub_sub_cancel,mul_assoc]
  constructor
  · rw [he]
    have hi : Integrable f := newton_finite hn (norm_nonneg A) mk mb hk hb x
    have ht := (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hi
    exact ht
  have hx := radius_nn x
  rw [pairIntegral,he,integral_sub_left_eq_self f volume x,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1 + radial x)^n),mul_comm (kernelConstant n)]
  exact weighted_potential hn (norm_nonneg A) mk mb hk hb x

theorem pairDensity_integrable {n : ℕ} (hn : n ≤ 2) (A : pairAmp) (x : Space) :
    Integrable (pairDensity n A x) := (pair_estimates hn A x).1

theorem pairIntegral_bound {n : ℕ} (hn : n ≤ 2) (A : pairAmp) (x : Space) :
    |pairIntegral n A x| ≤ kernelConstant n * ‖A‖ := (pair_estimates hn A x).2

end Dust.Spectral
