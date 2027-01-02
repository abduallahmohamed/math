import Ring.GlobalInverse
import Ring.SmoothInverse
import Ring.PositiveJac
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Dust.Finite

def deform (u : XY → XY) (p : XY) := p + u p
def undo (u : XY → XY) := Function.invFun (deform u)

structure SmallChange (u : XY → XY) (k : NNReal) : Prop where
  smooth : ContDiff ℝ 1 u
  small : k < 1
  bound : ∀ p, ‖fderiv ℝ u p‖ ≤ k

namespace SmallChange
variable {u : XY → XY} {k : NNReal} (h : SmallChange u k)
include h

lemma lip : LipschitzWith k u :=
  lipschitzWith_of_nnNorm_fderiv_le (h.smooth.differentiable one_ne_zero)
    (fun p => NNReal.coe_le_coe.mp (h.bound p))

lemma forward : ContDiff ℝ 1 (deform u) := contDiff_id.add h.smooth

lemma jac (p : XY) :
    fderiv ℝ (deform u) p = ContinuousLinearMap.id ℝ XY + fderiv ℝ u p := by
  change fderiv ℝ (id + u) p = _
  rw [fderiv_add differentiableAt_id (h.smooth.differentiable one_ne_zero p), fderiv_id]

theorem positive (p : XY) : 0 < (fderiv ℝ (deform u) p).det := by
  rw [h.jac]
  exact det_add_pos _ ((h.bound p).trans_lt (NNReal.coe_lt_coe.mpr h.small))

lemma left : Function.LeftInverse (undo u) (deform u) :=
  Function.leftInverse_invFun (small_bijective h.small h.lip).injective

lemma right : Function.RightInverse (undo u) (deform u) :=
  Function.rightInverse_invFun (small_bijective h.small h.lip).surjective

theorem backward : ContDiff ℝ 1 (undo u) := by
  apply smooth_inverse h.forward h.left h.right
  intro p
  have hd := (h.positive p).ne'
  exact LinearMap.ker_eq_bot'.mp (by_contra fun hn => hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))

theorem inverse_lip : LipschitzWith (1-k)⁻¹ (undo u) := small_inverse_lipschitz h.small h.lip

theorem inverse_close (p : XY) :
    ‖fderiv ℝ (undo u) p - ContinuousLinearMap.id ℝ XY‖ ≤
      (k : ℝ) / (1 - k) := by
  have he : undo u - id = -(u ∘ undo u) := by
    ext1 q
    have hv : undo u q + u (undo u q) = q := h.right q
    change undo u q - q = -u (undo u q)
    calc
      _ = undo u q - (undo u q + u (undo u q)) := congrArg (undo u q - ·) hv.symm
      _ = _ := by abel
  rw [← fderiv_id, ← fderiv_sub (h.backward.differentiable one_ne_zero p) differentiableAt_id, he]
  have hl := (h.lip.comp h.inverse_lip).neg
  have hb := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := p) hl
  simpa only [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_sub h.small.le,NNReal.coe_one,
    div_eq_mul_inv] using hb

theorem inverse_deriv (p : XY) :
    (fderiv ℝ (undo u) (deform u p)).comp (fderiv ℝ (deform u) p) =
      ContinuousLinearMap.id ℝ XY := by
  rw [← fderiv_comp p (h.backward.differentiable one_ne_zero _)
    (h.forward.differentiable one_ne_zero _), h.left.id, fderiv_id]

end SmallChange
end Dust.Finite
