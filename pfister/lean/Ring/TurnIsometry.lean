import Ring.CircleTurn
import Ring.DiskSpace

noncomputable section
open Dust.Clock Dust.Finite
namespace Dust.Spectral

lemma xy_rad_eq_norm (p : Plane) : rad (Finite.xy p) = ‖p‖ := by
  rw [rad,xy_norm_sq,Real.sqrt_sq (norm_nonneg _)]

def turnIsometry (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv := Finite.xy.toLinearEquiv.trans
    (((turnXYLinear θ).equivOfDetNeZero ((turnXY_det θ).trans_ne one_ne_zero)).trans
      Finite.xy.symm.toLinearEquiv)
  norm_map' p := by
    change ‖Finite.xy.symm (turnXY θ (Finite.xy p))‖ = _
    rw [← xy_rad_eq_norm,Finite.xy.apply_symm_apply,rad_turnXY,xy_rad_eq_norm]

lemma xy_turnIsometry (θ : ℝ) (p : Plane) :
    Finite.xy (turnIsometry θ p) = turnXY θ (Finite.xy p) :=
  Finite.xy.apply_symm_apply _

lemma turnIsometry_zero (p : Plane) : turnIsometry 0 p = p := by
  apply Finite.xy.injective
  rw [xy_turnIsometry]
  simp [turnXY]

lemma turnIsometry_add (θ φ : ℝ) (p : Plane) :
    turnIsometry (θ+φ) p = turnIsometry θ (turnIsometry φ p) := by
  apply Finite.xy.injective
  rw [xy_turnIsometry,xy_turnIsometry,xy_turnIsometry]
  ext <;> simp [turnXY,Real.cos_add,Real.sin_add] <;> ring

lemma turnIsometry_continuous (p : Plane) : Continuous (fun θ => turnIsometry θ p) := by
  change Continuous (fun θ => Finite.xy.symm (turnXY θ (Finite.xy p)))
  apply Finite.xy.symm.continuous.comp
  unfold turnXY
  fun_prop

end Dust.Spectral
