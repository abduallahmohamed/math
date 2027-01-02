import Ring.LocalSingular
import Ring.RadialTriangle
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

def massWeight (z : Space) := (1 + radial z)⁻¹ ^ 4

def nearWeight (n : ℕ) (z : Space) :=
  (1 + radial z)^n * massWeight z * (radial z)⁻¹ ^ n

lemma radius_nn (z : Space) : 0 ≤ radial z :=
  (norm_nonneg z).trans (space_norm_le_radial z)

lemma massWeight_nn (z : Space) : 0 ≤ massWeight z := by
  have := radius_nn z
  unfold massWeight
  positivity

lemma massWeight_anti {x y : Space} (h : radial x ≤ radial y) :
    massWeight y ≤ massWeight x := by
  have := radius_nn x
  have := radius_nn y
  exact pow_le_pow_left₀ (by positivity : 0 ≤ (1 + radial y)⁻¹)
    (inv_anti₀ (by positivity) (by linarith : 1 + radial x ≤ 1 + radial y)) 4

lemma nearWeight_large (n : ℕ) (z : Space) (hz : 1 ≤ radial z) :
    nearWeight n z ≤ 2^n * massWeight z := by
  have h : (1 + radial z) * (radial z)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < radial z)]
    linarith
  unfold nearWeight
  rw [mul_right_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (massWeight_nn z)

lemma nearWeight_integrable (hn : n ≤ 2) : Integrable (nearWeight n) := by
  have ha : Integrable (massWeight) := radial_decay
  have hb := (local_singular n hn).integrable_indicator measurableSet_ball
  refine ((ha.add hb).const_mul (2^n : ℝ)).mono' ?_ (Eventually.of_forall ?_)
  · apply Measurable.aestronglyMeasurable
    have hr := radial_cont.measurable
    unfold nearWeight massWeight
    fun_prop
  intro z
  have h := radius_nn z
  have hm := massWeight_nn z
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ nearWeight n z by unfold nearWeight; positivity)]
  by_cases hz : 1 ≤ radial z
  · apply (nearWeight_large n z hz).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Pi.add_apply, le_add_iff_nonneg_right]
    apply indicator_nonneg
    intro x _
    positivity
  have hw : massWeight z ≤ 1 := by
    unfold massWeight
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hi : (radial z)⁻¹ ≤ ‖z‖⁻¹ := by
    by_cases he : z = 0
    · simp [he,radial,radiusSq,Dust.xy]
    exact inv_anti₀ (norm_pos_iff.mpr he) (space_norm_le_radial z)
  have hz' : z ∈ Metric.ball (0 : Space) 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (space_norm_le_radial z).trans_lt (lt_of_not_ge hz)
  simp only [Pi.add_apply,indicator_of_mem hz']
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) (by positivity))
  exact mul_le_mul ((mul_le_of_le_one_right (by positivity : 0 ≤ (1 + radial z)^n) hw).trans
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + radial z ≤ 2) _))
    (pow_le_pow_left₀ (by positivity) hi _) (by positivity) (by positivity)

end Dust.Spectral
