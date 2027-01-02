import Ring.SignedSource
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace Dust.Finite

/-- Joint smoothness off the diagonal and away from the axis, without a
uniform gap between the target annulus and the closed source disk. -/
theorem ring_kernel_smooth {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/24) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun z : XY × XY => sample id (radialPart ε a b) z.2 z.1)
      ({p : XY | 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16} ×ˢ closedRegion 2) := by
  let U := {z : XY × XY | 0 < 1 + ε*z.2.1} ∩ {z | 0 < 1 + ε*z.1.1} ∩
    {z | 0 < (z.1.1-z.2.1)^2+(z.1.2-z.2.2)^2}
  have ho : IsOpen U := by
    refine ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).inter
      (isOpen_lt continuous_const ?_)
    all_goals fun_prop
  have hsub : ({p : XY | 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16} ×ˢ closedRegion 2) ⊆ U := by
    rintro ⟨⟨x,y⟩,⟨s,t⟩⟩ ⟨⟨hl,hu⟩,hs⟩
    change s^2+t^2 ≤ (2:ℝ)^2 at hs
    change 4 < x^2+y^2 at hl
    change x^2+y^2 < 16 at hu
    have hx : -4 ≤ x := by nlinarith [sq_nonneg y]
    have ht : -4 ≤ s := by nlinarith [sq_nonneg t]
    refine ⟨⟨?_,?_⟩,?_⟩
    · change 0 < 1 + ε*s
      nlinarith
    · change 0 < 1 + ε*x
      nlinarith
    · change 0 < (x-s)^2+(y-t)^2
      by_cases h : x = s
      · have h' : y ≠ t := by intro h'; subst x y; linarith
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  let f := fun z : XY × XY => component ε (1+ε*z.2.1) a b (z.1.1-z.2.1) (z.1.2-z.2.2)
  have hc : ContDiffOn ℝ ∞ f.uncurry (U ×ˢ Icc (0:ℝ) 1) := by
    rintro ⟨⟨⟨x,y⟩,⟨s,t⟩⟩,θ⟩ ⟨⟨⟨hs,hx⟩,hd⟩,_⟩
    have hr : 0 < 1+ε*s+ε*(x-s) := by
      rw [show 1+ε*s+ε*(x-s) = 1+ε*x by ring]
      exact hx
    have ps : 0 < sep ε (1+ε*s) (x-s) (y-t) θ :=
      add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos he) hd)
        (mul_nonneg (mul_pos (mul_pos (by norm_num) hs) hr).le (sq_nonneg _))
    have pd := (mul_pos ps (sqrt_pos.mpr ps)).ne'
    apply ContDiffAt.contDiffWithinAt
    unfold Function.uncurry f component sep chord
    fun_prop (disch := first | exact pd | exact ps.ne')
  exact (ContDiffOn.parametric_integral (f := f) (μ := volume) (n := ⊤) ho
    isCompact_Icc Ioc_subset_Icc_self hc measure_Ioc_lt_top.ne).mono hsub

end Dust.Finite
#print axioms Dust.Finite.ring_kernel_smooth
