import Ring.ShellAlgebra

noncomputable section
open Dust.Finite Dust.Spectral MeasureTheory Set
namespace Dust.Clock

def logSample (u : XY → XY) (x y : XY) : ℂ :=
  (density y:ℂ) * (asC (deform u x) - asC (deform u y))⁻¹

set_option maxHeartbeats 900000 in
lemma logSample_integral (u : XY → XY) (x : XY) (hi : Integrable (logSample u x)) :
    (∫ y, logSample u x y) =
      (signedField u (closedRegion (3/2)) density (flatPart 1 0) (deform u x) : ℂ) -
      (signedField u (closedRegion (3/2)) density (flatPart 0 1) (deform u x) : ℂ) * Complex.I := by
  let f := fun a b y => density y * sample (deform u) (flatPart a b) y (deform u x)
  have he : logSample u x = fun y => (f 1 0 y:ℂ) - (f 0 1 y:ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;>
      simp only [logSample,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.inv_re,
        Complex.inv_im,Complex.normSq_apply,asC,f,sample,flatPart,sq] <;> ring
  have h₁ : Integrable (f 1 0) := by
    convert hi.re using 1
    funext y
    simp [he]
  have h₂ : Integrable (f 0 1) := by
    convert hi.im.neg using 1
    funext y
    simp [he]
  have hf (a b : ℝ) (h : Integrable (f a b)) :
      signedField u (closedRegion (3/2)) density (flatPart a b) (deform u x) = ∫ y, f a b y := by
    have hs := measurableSet_closedRegion (3/2)
    have ht : Function.support (f a b) ⊆ closedRegion (3/2) := by
      intro y hy
      exact density_support (show y ∈ Function.support density from
        fun hz => hy (by simp [f,hz]))
    rw [signedField_integral hs density_smooth.continuous.measurable _ _ h.integrableOn]
    change (∫ y in closedRegion (3/2), f a b y) = _
    rw [← integral_indicator hs,indicator_eq_self.mpr ht]
  rw [he,hf 1 0 h₁,hf 0 1 h₂]
  dsimp only
  have h₃ : Integrable (fun y => (f 1 0 y:ℂ)) := h₁.ofReal
  have h₄ : Integrable (fun y => (f 0 1 y:ℂ) * Complex.I) := h₂.ofReal.mul_const Complex.I
  rw [integral_sub h₃ h₄,
    integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]

end Dust.Clock
