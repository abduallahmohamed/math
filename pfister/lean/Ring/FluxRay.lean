import Ring.SphereThree
import Ring.RayTest
import Ring.HalfSlope
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

lemma direction_spatial (φ : Space → ℝ) (x v : Space) :
    fderiv ℝ φ x v = ∑ k : Fin 3, v k * partialD k.succ φ x := by
  have he : v = ∑ k : Fin 3, v k • axisStep k := by
    ext i
    simp [axisStep,spacePart,basis,Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [he,map_sum]
  simp [partialD,axisStep]

lemma flux_ray (φ : Space → ℝ) (y v : Space) (hv : radial v = 1)
    (r : ℝ) (hr : 0 < r) :
    r^2 * (∑ k : Fin 3, fluxKernel k (r • v) * partialD k.succ φ (y + r • v)) =
      fderiv ℝ φ (y + r • v) v := by
  rw [direction_spatial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [fluxKernel,radial_scale,hv,abs_of_pos hr,mul_one,Pi.smul_apply,smul_eq_mul]
  field_simp

end Dust.Spectral
