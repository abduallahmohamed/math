import Ring.WeakIdentity
import Ring.ForceResponse

open Filter Topology
namespace Dust.Spectral
variable {r : ℝ}

theorem shapeOp_zero (hr : 1 < r-1) : shapeOp hr 0 = 0 := by
  have hd : driftCoord hr 0 = 0 := drift_zero hr 0
  apply ContinuousLinearMap.ext
  intro v
  simp [shapeOp,shapeRow,columnOp,strongDrift,hd]

theorem recover_near (hr : 1 < r-1) (n : ℕ) :
    ∀ᶠ q : Shape in 𝓝 0, ‖radiusOp hr q‖ < 1 ∧ ‖(qAction n r).op‖ * ‖shapeOp hr q‖ < 1 := by
  have hz : ‖radiusOp hr 0‖ < 1 := by simp [radiusOp,radiusTerm]
  have h₁ := (radius_smooth hr).continuous.continuousAt.norm.eventually (gt_mem_nhds hz)
  have h₂ : ‖(qAction n r).op‖ * ‖shapeOp hr 0‖ < 1 := by simp [shapeOp_zero]
  exact h₁.and ((continuousAt_const.mul (shapeOp_smooth hz).continuousAt.norm).eventually
    (gt_mem_nhds h₂))

end Dust.Spectral
#print axioms Dust.Spectral.recover_near
