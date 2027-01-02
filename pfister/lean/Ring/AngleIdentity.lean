import Ring.AngleData

open Real
noncomputable section
namespace Dust.Finite

theorem angle_identity {e : ℝ} (he : 0 < e) (s a b x z t : ℝ) :
    e * component e (1+e*s) a b x z (e*t) =
      (1+t^2)⁻¹ * angleKernel a b (angleData e t) (s,x,z) := by
  have hp : 0 < shrink t := by unfold shrink; positivity
  have hsq : (1+t^2)⁻¹ = shrink t ^ 2 := by
    rw [shrink, inv_pow, sq_sqrt (by positivity)]
  have hd : angleDen (angleData e t) (s,x,z) = shrink t ^ 2 * scaledSep e s x z t := by
    simp only [angleDen, angleData, scaledSep]
    ring
  rw [component_rescale he, hsq, angleKernel, hd, sqrt_mul (sq_nonneg _), sqrt_sq hp.le,
    ← mul_div_assoc, ← mul_div_mul_left (scaledNumerator e s a b x z t) _ (pow_ne_zero 3 hp.ne')]
  congr 1
  · simp only [angleData, scaledNumerator]
    ring
  · ring

end Dust.Finite
#print axioms Dust.Finite.angle_identity
