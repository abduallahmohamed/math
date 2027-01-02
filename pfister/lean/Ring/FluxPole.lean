import Ring.FluxRay
import Ring.SpacePolar
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

open scoped ContDiff
open Real

theorem flux_pole_c1 {φ f : Space → ℝ} (hd : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (y : Space) (c : ℝ) (hi : Integrable f)
    (he : ∀ x, f x = (∑ k : Fin 3, fluxKernel k (x-y) * partialD k.succ φ x) * c) :
    (∫ x, f x) = -(4*π) * (c * φ y) := by
  have hi' : Integrable (fun z => f (y+z)) :=
    (measurePreserving_add_left volume y).integrable_comp_of_integrable hi
  rw [← integral_add_left_eq_self f y,space_polar hi']
  let E := EuclideanSpace ℝ (Fin 3)
  have hr (θ : Metric.sphere (0 : E) 1) :
      (∫ r in Ioi (0:ℝ), r^2 * f (y + r • θ.val.ofLp)) = -φ y * c := by
    have hv := radial_unit θ
    have hn : θ.val.ofLp ≠ 0 := by
      intro h
      simp [h,radial,radiusSq,Dust.xy] at hv
    rw [← ray_test hd hs y _ hn,← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r h
    dsimp only
    rw [he,add_sub_cancel_left,← mul_assoc,flux_ray φ y _ hv r h]
  simp_rw [hr]
  rw [integral_const,sphere_three,smul_eq_mul]
  ring

theorem flux_pole {φ f : Space → ℝ} (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (y : Space) (c : ℝ) (hi : Integrable f)
    (he : ∀ x, f x = (∑ k : Fin 3, fluxKernel k (x-y) * partialD k.succ φ x) * c) :
    (∫ x, f x) = -(4*π) * (c * φ y) :=
  flux_pole_c1 (hd.of_le (by simp)) hs y c hi he

end Dust.Spectral
