import Ring.NewtonAsymptotic
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

def halfSlope (v : Space) (t : ℝ) (z : Space) :=
  ((gravKernel (z + t • v) - gravKernel z) / t) *
    (radial (z + t • v) / (radial z + radial (z + t • v)))

lemma radial_pos_ne {z : Space} (h : z ≠ 0) : 0 < radial z :=
  (norm_pos_iff.mpr h).trans_le (space_norm_le_radial z)

lemma halfSlope_split (v : Space) (t : ℝ) (z : Space) :
    (gravKernel (z + t • v) - gravKernel z) / t =
      halfSlope v t z + halfSlope v (-t) (z + t • v) := by
  unfold halfSlope
  rw [neg_smul,add_neg_cancel_right]
  rcases (radius_nn z).eq_or_lt with h|h
  · rcases (radius_nn (z + t • v)).eq_or_lt with e|e
    · simp [gravKernel,← h,← e]
    · rw [← h,zero_add,add_zero,div_self e.ne']; simp
  have := radius_nn (z + t • v)
  rw [div_neg,← neg_div,neg_sub,add_comm (radial (z + t • v)),← mul_add,← add_div,
    add_comm (radial (z + t • v)),div_self (by positivity),mul_one]


def axisStep (k : Fin 3) : Space := spacePart (basis k.succ)

lemma radial_step (k : Fin 3) (t : ℝ) : radial (t • axisStep k) = |t| := by
  fin_cases k <;> simp [axisStep,spacePart,basis,Real.sqrt_sq_eq_abs,radial,radiusSq,Dust.xy]

lemma halfSlope_bound (k : Fin 3) (t : ℝ) {z : Space} (hz : z ≠ 0) :
    |halfSlope (axisStep k) t z| ≤ (radial z)⁻¹ ^ 2 := by
  let w := z + t • axisStep k
  have hp := radial_pos_ne hz
  have ha : |radial z - radial w| ≤ |t| := by
    rw [abs_sub_comm]
    simpa only [sub_neg_eq_add,radial_neg_eq,radial_step,w] using
      radial_abs_sub z (-(t • axisStep k))
  change |((radial w)⁻¹ - (radial z)⁻¹) / t * (radial w / (radial z + radial w))| ≤ _
  by_cases ht : t = 0
  · simp [ht]; positivity
  rcases (radius_nn w).eq_or_lt with he|he
  · rw [← he]; simp; positivity
  rw [show ((radial w)⁻¹ - (radial z)⁻¹) / t * (radial w / (radial z + radial w)) =
    (radial z - radial w) / t / (radial z * (radial z + radial w)) by field_simp]
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < radial z * (radial z + radial w))]
  apply le_trans (div_le_div_of_nonneg_right
    (div_le_one_of_le₀ ha (abs_nonneg _)) (by positivity))
  rw [one_div,inv_pow]
  exact inv_anti₀ (by positivity) (by nlinarith)

end Dust.Spectral
