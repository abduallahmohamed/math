import Ring.Density
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Filter
namespace Dust.Finite

/-- A global inverse agrees locally with the inverse function theorem's smooth map. -/
theorem smooth_inverse {X Y : XY → XY} (hx : ContDiff ℝ 1 X)
    (hl : Function.LeftInverse Y X) (hr : Function.RightInverse Y X)
    (hd : ∀ p v, fderiv ℝ X p v = 0 → v = 0) : ContDiff ℝ 1 Y := by
  rw [contDiff_iff_contDiffAt]
  intro q
  obtain ⟨p,rfl⟩ := hr.surjective q
  have hi : Function.Injective (fderiv ℝ X p).toLinearMap := by
    intro v w h
    apply sub_eq_zero.mp
    apply hd p
    rw [map_sub,sub_eq_zero]
    exact h
  let e : XY ≃L[ℝ] XY :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ X p).toLinearMap hi).toContinuousLinearEquiv
  have h : HasFDerivAt X (e : XY →L[ℝ] XY) p := (hx.differentiable one_ne_zero p).hasFDerivAt
  have hc : ContDiffAt ℝ 1 X p := hx.contDiffAt
  apply (hc.to_localInverse h one_ne_zero).congr_of_eventuallyEq
  exact (hc.hasStrictFDerivAt h one_ne_zero).localInverse_unique (Eventually.of_forall hl)

end Dust.Finite
#print axioms Dust.Finite.smooth_inverse
