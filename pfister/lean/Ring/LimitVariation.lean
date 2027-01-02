import Ring.Primitive
import Ring.Finite

/-! Limiting variation of the rescaled angular force. If F tends to 1,
the primitive 3F − F³ tends to 2 and cancels the extra denominator. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Dust.Finite

private def unitRay (d t : ℝ) := π*t / √(d+(π*t)^2)
private def rayDensity (d t : ℝ) := π*d / ((d+(π*t)^2) * √(d+(π*t)^2))
private def correction (d t : ℝ) := 3 * d / (d+(π*t)^2) * rayDensity d t

private theorem ray_deriv {d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (unitRay d) (rayDensity d t) t := by
  have v : HasDerivAt (fun s => π*s) π t := by
    simpa using (hasDerivAt_id' t).const_mul π
  have h : 0 < d + (π*t)^2 := by positivity
  have h' := Real.sqrt_pos.mpr h
  have w : HasDerivAt (fun s => d+(π*s)^2) (2*(π*t)*π) t := by
    simpa using (v.pow 2).const_add d
  unfold unitRay rayDensity
  convert v.div (w.sqrt h.ne') h'.ne' using 1
  rw [Real.sq_sqrt h.le]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem correction_deriv {d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (fun s => 3 * unitRay d s - (unitRay d s)^3) (correction d t) t := by
  have h := ray_deriv hd t
  have he : 1 - (unitRay d t)^2 = d / (d+(π*t)^2) := by
    unfold unitRay
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  convert (h.const_mul 3).sub (h.pow 3) using 1
  unfold correction
  rw [show 3*d/(d+(π*t)^2) = 3 * (d/(d+(π*t)^2)) by ring, ← he]
  norm_num
  ring

private theorem ray_tendsto {d : ℝ} (hd : 0 < d) :
    Tendsto (unitRay d) atTop (𝓝 1) := by
  have hi : Tendsto (fun s : ℝ => (π*s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop pi_pos tendsto_id)
  have h : Tendsto (fun s : ℝ => d*((π*s)⁻¹)^2 + 1) atTop (𝓝 1) := by
    simpa using ((hi.pow 2).const_mul d).add_const 1
  have lim : Tendsto (fun s : ℝ => (√(d*((π*s)⁻¹)^2 + 1))⁻¹) atTop (𝓝 1) := by
    simpa using h.sqrt.inv₀ (by simp)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hp := mul_pos pi_pos hs
  have he : d*((π*s)⁻¹)^2 + 1 = (d+(π*s)^2)/(π*s)^2 := by field_simp
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq hp.le, inv_div]
  rfl

private theorem ray_integral {d : ℝ} (hd : 0 < d) (A B : ℝ) :
    (∫ t in Ioi (0:ℝ), A * rayDensity d t - B * correction d t) = A - 2 * B := by
  have h1 := ray_tendsto hd
  have h2 : Tendsto (fun t => 3 * unitRay d t - (unitRay d t)^3) atTop (𝓝 2) := by
    convert (h1.const_mul 3).sub (h1.pow 3) using 2
    norm_num
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ rayDensity d t := fun _ _ => by
    unfold rayDensity
    positivity
  have hp' : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ correction d t := fun _ _ => by
    unfold correction rayDensity
    positivity
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => ray_deriv hd t) hp h1
  have k := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => correction_deriv hd t) hp' h2
  have hi := integrableOn_Ioi_deriv_of_nonneg' (fun t _ => ray_deriv hd t) hp h1
  have ki := integrableOn_Ioi_deriv_of_nonneg' (fun t _ => correction_deriv hd t) hp' h2
  rw [integral_sub (hi.integrable.const_mul A) (ki.integrable.const_mul B), integral_const_mul,
    integral_const_mul, h, k]
  simp [unitRay, mul_comm]

theorem limit_variation_integral {x z a b u w : ℝ} (hd : 0 < x^2 + z^2) :
    (∫ t in Ioi (0:ℝ), π*(a*u+b*w) /
      ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)) -
      π*(a*x+b*z) / ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)) *
        (3*(x*u+z*w)/(x^2+z^2+(π*t)^2))) =
      (a*u+b*w)/(x^2+z^2) - 2*(a*x+b*z)*(x*u+z*w)/(x^2+z^2)^2 := by
  convert ray_integral hd ((a*u+b*w)/(x^2+z^2)) ((a*x+b*z)*(x*u+z*w)/(x^2+z^2)^2) using 1
  · apply integral_congr_ae
    filter_upwards with t
    unfold correction rayDensity
    field_simp
  · ring
end Dust.Finite
#print axioms Dust.Finite.limit_variation_integral
