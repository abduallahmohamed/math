import Ring.Finite
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Evaluation of the full limiting integral on the rescaled azimuthal ray. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Dust.Finite

private theorem slope_primitive {d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (fun s => π*s / √(d+(π*s)^2))
      (π*d / ((d+(π*t)^2) * √(d+(π*t)^2))) t := by
  have v : HasDerivAt (fun s => π*s) π t := by
    simpa using (hasDerivAt_id' t).const_mul π
  have h : 0 < d + (π*t)^2 := by positivity
  have h' := Real.sqrt_pos.mpr h
  have w : HasDerivAt (fun s => d+(π*s)^2) (2*(π*t)*π) t := by
    simpa using (v.pow 2).const_add d
  convert v.div (w.sqrt h.ne') h'.ne' using 1
  rw [Real.sq_sqrt h.le]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem limit_primitive {d : ℝ} (hd : 0 < d) :
    Tendsto (fun s : ℝ => π*s / √(d+(π*s)^2)) atTop (𝓝 1) := by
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

theorem limit_integral {x z a b : ℝ} (hd : 0 < x^2 + z^2) :
    (∫ t in Ioi (0:ℝ), π * (a*x+b*z) /
      ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2))) = (a*x+b*z)/(x^2+z^2) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0:ℝ))
    (g' := fun t => π*(x^2+z^2) / ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)))
    (fun t _ => slope_primitive hd t) (fun _ _ => by positivity) (limit_primitive hd)
  simp only [mul_zero, zero_div, sub_zero] at h
  convert congrArg (fun v => (a*x+b*z)/(x^2+z^2) * v) h using 1
  · simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    field_simp
  · simp
end Dust.Finite
#print axioms Dust.Finite.limit_integral
