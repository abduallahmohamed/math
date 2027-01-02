import Ring.MovingPair
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SpaceChange (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  u : E →ₗ[ℝ] (Space → Space)
  smooth : ∀ v, ContDiff ℝ 1 (u v)
  cost : ℝ
  nonneg : 0 ≤ cost
  bound : ∀ v x, ‖fderiv ℝ (u v) x‖ ≤ cost * ‖v‖

def movedPoint (L : SpaceChange E) (v : E) (x : Space) := x + L.u v x

lemma moved_jac (L : SpaceChange E) (v : E) (x : Space) :
    fderiv ℝ (movedPoint L v) x = ContinuousLinearMap.id ℝ Space + fderiv ℝ (L.u v) x := by
  change fderiv ℝ (id + L.u v) x = _
  rw [fderiv_add differentiableAt_id ((L.smooth v).differentiable one_ne_zero x),fderiv_id]

theorem change_lip (L : SpaceChange E) (v : E) :
    LipschitzWith ⟨L.cost * ‖v‖,mul_nonneg L.nonneg (norm_nonneg _)⟩ (L.u v) :=
  lipschitzWith_of_nnNorm_fderiv_le ((L.smooth v).differentiable one_ne_zero)
    (fun x => NNReal.coe_le_coe.mp (L.bound v x))
end Dust.Spectral
