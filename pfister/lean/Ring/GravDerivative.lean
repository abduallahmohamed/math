import Ring.NewtonAsymptotic
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Dust.Spectral

/-- Cartesian derivative of the positive inverse-distance kernel away from its pole. -/
theorem grav_fderiv (z : Space) (hz : z ≠ 0) :
    HasFDerivAt gravKernel
      (-(∑ k : Fin 3, fluxKernel k z • (ContinuousLinearMap.proj k : Space →L[ℝ] ℝ))) z := by
  have hr : 0 < radial z := (norm_pos_iff.mpr hz).trans_le (space_norm_le_radial z)
  have ht : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0 :=
    (Real.sqrt_pos.mp (show 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) from hr)).ne'
  have hp (i : Fin 3) := (hasFDerivAt_apply (𝕜:=ℝ) i z).pow 2
  have hd := (((hp 0).fun_add (hp 1)).fun_add (hp 2)).sqrt ht
  convert (hasDerivAt_inv hr.ne').comp_hasFDerivAt z hd using 1
  · rfl
  ext v
  simp only [Fin.sum_univ_three,fluxKernel,neg_apply,
    add_apply,smul_apply,ContinuousLinearMap.proj_apply,
    smul_eq_mul,nsmul_eq_mul]
  change _ = -((radial z)^2)⁻¹ * (1 / (2 * radial z) * _)
  norm_num
  field_simp
  ring

end Dust.Spectral
