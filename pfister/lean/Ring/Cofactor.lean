import Ring.LocalizedLabel
import Mathlib.LinearAlgebra.Basis.Fin

noncomputable section
namespace Dust.Finite

theorem det_xy (L : XY →L[ℝ] XY) :
    L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem adj_action (L : XY →L[ℝ] XY) (v : XY) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

def cofX (u : XY → XY) (p : XY) : XY :=
  (1+(fderiv ℝ u p (0,1)).2, -(fderiv ℝ u p (1,0)).2)

def cofZ (u : XY → XY) (p : XY) : XY :=
  (-(fderiv ℝ u p (0,1)).1, 1+(fderiv ℝ u p (1,0)).1)

namespace SmallChange
variable {u : XY → XY} {k : NNReal}

private theorem det_action (h : SmallChange u k) (p v w : XY)
    (hw : fderiv ℝ (deform u) p w = (fderiv ℝ (deform u) p).det • v) :
    (fderiv ℝ (deform u) p).det • fderiv ℝ (undo u) (deform u p) v = w := by
  rw [← map_smul, ← hw, ← ContinuousLinearMap.comp_apply, h.inverse_deriv]
  rfl

theorem cof_x (h : SmallChange u k) (p : XY) :
    (fderiv ℝ (deform u) p).det • fderiv ℝ (undo u) (deform u p) (1,0) = cofX u p := by
  apply h.det_action
  rw [adj_action,det_xy,h.jac]
  ext <;> simp [cofX] <;> ring

theorem cof_z (h : SmallChange u k) (p : XY) :
    (fderiv ℝ (deform u) p).det • fderiv ℝ (undo u) (deform u p) (0,1) = cofZ u p := by
  apply h.det_action
  rw [adj_action,det_xy,h.jac]
  ext <;> simp [cofZ] <;> ring

end SmallChange
end Dust.Finite
#print axioms Dust.Finite.SmallChange.cof_x
#print axioms Dust.Finite.SmallChange.cof_z
