import Ring.StrongSmall

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {k : NNReal}
set_option maxHeartbeats 1200000

structure ChartInputs (hr : 1 < r-1) (u : XY → XY) (x : Pair) : Prop where
  f : ∀ p, sobolevEmbed hr (down r x).1 p = ((u (xy p)).1 : ℂ)
  fx : ∀ p, sobolevEmbed hr (partialOp r 0 x.1) p = ((fderiv ℝ u (xy p) (1,0)).1 : ℂ)
  fy : ∀ p, sobolevEmbed hr (partialOp r 1 x.1) p = ((fderiv ℝ u (xy p) (0,1)).1 : ℂ)
  gx : ∀ p, sobolevEmbed hr (partialOp r 0 x.2) p = ((fderiv ℝ u (xy p) (1,0)).2 : ℂ)
  gy : ∀ p, sobolevEmbed hr (partialOp r 1 x.2) p = ((fderiv ℝ u (xy p) (0,1)).2 : ℂ)

def jacExcess (hr : 1 < r-1) (x : Pair) : Coeff :=
  partialOp r 0 x.1 + partialOp r 1 x.2 +
    strongMul hr (partialOp r 0 x.1) (partialOp r 1 x.2) -
    strongMul hr (partialOp r 1 x.1) (partialOp r 0 x.2)

theorem jac_smooth (hr : 1 < r-1) : ContDiff ℝ ∞ (jacExcess hr) := by
  unfold jacExcess
  fun_prop

theorem jac_value {hr : 1 < r-1} {x : Pair} (h : SmallChange u k)
    (H : ChartInputs hr u x) (p : Plane) :
    1 + sobolevEmbed hr (jacExcess hr x) p =
      ((fderiv ℝ (deform u) (xy p)).det : ℂ) := by
  rw [det_xy,h.jac]
  simp only [jacExcess,map_add,map_sub,add_apply,sub_apply,strongMul_apply,H.fx,H.gy,H.fy,H.gx,
    ContinuousLinearMap.id_apply,Prod.fst_add,Prod.snd_add,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_zero]
  ring

end Dust.Spectral
