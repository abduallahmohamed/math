import Ring.TraceEnergy
import Ring.PlaneLocalRep
import Ring.DriftBound
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}


def TurnBound (ε : ℝ) (Y : XY → XY) (s t : ℝ) (χ : TraceCut) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Spectral.Coeff) (f : XY → ℝ), PlaneRep s x f →
    ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ y : Coeff, LocalRep t y (χ.val * (f ∘ tubeLabel ε Y)) ∧ ‖y‖ ≤ C * ‖x‖

theorem turn_meridian (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    {f : XY → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ g : XY → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∀ p : Space, f (tubeLabel ε Y p) = g (cylR p,p 2)) ∧
      (∫ p, g p ^ 2) ≤ ε^2 * 5 * ∫ p, f p ^ 2 := by
  let H : XY ≃ₜ XY := {
    toFun := meridian ε Y
    invFun := fun p => undo Y (ε⁻¹ • (p - (1,0)))
    left_inv := fun p => by
      simp only [meridian,add_sub_cancel_left,inv_smul_smul₀ he.1.ne',hy.small.left p]
    right_inv := fun p => by
      simp only [meridian,hy.small.right _,smul_inv_smul₀ he.1.ne',add_sub_cancel]
    continuous_toFun := (show Differentiable ℝ (meridian ε Y) from
      fun a => (meridian_deriv hy ε a).differentiableAt).continuous
    continuous_invFun := hy.inverse.continuous.comp (by fun_prop) }
  refine ⟨f ∘ H.symm,hf.comp H.symm.continuous,hc.comp_homeomorph H.symm,?_,?_⟩
  · intro p
    rw [tubeLabel,← undo_section he hy]
    change f (undo Y _) = f (undo Y (ε⁻¹ • ((cylR p,p 2) - (1,0))))
    simp [sectionAt,div_eq_inv_mul]
  rw [meridian_integral hy he.1,← integral_const_mul]
  have hi : Integrable (fun p => f p ^ 2) := by
    simp_rw [sq]
    exact (hf.mul hf).integrable_of_hasCompactSupport hc.mul_left
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · apply Eventually.of_forall
    intro p
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hy.small.positive p).le) (sq_nonneg _)
  apply Eventually.of_forall
  intro p
  change _ * f (H.symm (H p)) ^ 2 ≤ _
  rw [H.symm_apply_apply]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hy.small.det_bound p))
    (sq_nonneg _)) (sq_nonneg _)

end Dust.Spectral.Spatial
