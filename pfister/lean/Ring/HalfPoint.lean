import Ring.HalfSlope
import Ring.GravDerivative
import Mathlib.Analysis.Calculus.LineDeriv.Basic

open Filter Topology
namespace Dust.Spectral

/-- At any nonzero separation the radial weight tends to one half. -/
theorem half_point (k : Fin 3) {z : Space} (hz : z ≠ 0) :
    Tendsto (fun t => halfSlope (axisStep k) t z) (𝓝[≠] (0:ℝ)) (𝓝 (-fluxKernel k z / 2)) := by
  have hd : HasDerivAt (fun t : ℝ => gravKernel (z + t • axisStep k)) (-fluxKernel k z) 0 := by
    have h := (grav_fderiv z hz).hasLineDerivAt (axisStep k)
    unfold HasLineDerivAt at h
    simpa [neg_apply,sum_apply,smul_apply,axisStep,spacePart,basis,Pi.single_apply] using h
  have hs : Tendsto (fun t : ℝ => (gravKernel (z + t • axisStep k) - gravKernel z) / t)
      (𝓝[≠] (0:ℝ)) (𝓝 (-fluxKernel k z)) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hd).congr'
    filter_upwards with t
    simp [slope_def_field]
  have hr : Tendsto (fun t : ℝ => radial (z + t • axisStep k))
      (𝓝[≠] (0:ℝ)) (𝓝 (radial z)) := by
    have hc : Continuous (fun t : ℝ => radial (z + t • axisStep k)) :=
      radial_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hp := radial_pos_ne hz
  have hi := hs.mul (hr.div (hr.const_add (radial z)) (by positivity))
  rw [show -fluxKernel k z * (radial z / (radial z + radial z)) =
    -fluxKernel k z / 2 by field_simp; ring] at hi
  exact hi

end Dust.Spectral
