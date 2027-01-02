import Ring.NewtonAsymptotic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open MeasureTheory
namespace Dust.Spectral

theorem sphere_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

theorem radial_euclidean (v : Space) :
    radial v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [radial,radiusSq,Dust.xy,Fin.sum_univ_three,Real.norm_eq_abs]

theorem radial_unit (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    radial θ.val.ofLp = 1 := by
  rw [radial_euclidean]
  simpa only [Metric.mem_sphere, dist_zero_right] using θ.property

theorem radial_scale (r : ℝ) (v : Space) : radial (r • v) = |r| * radial v := by
  rw [radial_euclidean, radial_euclidean, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

end Dust.Spectral
