import Ring.ShellMean

noncomputable section
open Real Complex MeasureTheory
namespace Dust.Clock
variable {r s : ℝ}

def secondShell (r s : ℝ) (k : ℤ) : ℂ :=
  ∫ θ in (-π)..π, circleMap 0 1 θ ^ k / ((r:ℂ) - s * circleMap 0 1 θ)^2

lemma shell_den (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) (θ : ℝ) :
    (r:ℂ) - s * circleMap 0 1 θ ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have hn := congrArg norm h
  simp [abs_of_pos hr,abs_of_pos hs] at hn
  exact hne hn

lemma second_cont (k : ℤ) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    Continuous (fun θ => circleMap 0 1 θ ^ k / ((r:ℂ) - s * circleMap 0 1 θ)^2) :=
  ((continuous_circleMap 0 1).zpow₀ k (fun _ => Or.inl (by simp))).div
    ((continuous_const.sub (continuous_const.mul (continuous_circleMap 0 1))).pow 2)
    (fun θ => pow_ne_zero _ (shell_den hr hs hne θ))

/-- Integrate a total angular derivative around the circle. Only separated
radii are used here, so both summands are integrable on this circle. -/
theorem second_by_parts (k : ℤ) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    secondShell r s (k+1) = -(k:ℂ)/s *
      (∫ θ in (-π)..π, circleMap 0 1 θ ^ k / ((r:ℂ) - s * circleMap 0 1 θ)) := by
  let z := circleMap 0 1
  let a := fun θ => z θ ^ k / ((r:ℂ) - s * z θ)
  let b := fun θ => z θ ^ (k+1) / ((r:ℂ) - s * z θ)^2
  have ha : Continuous a := ((continuous_circleMap 0 1).zpow₀ k
    (fun _ => Or.inl (by simp))).div (continuous_const.sub
      (continuous_const.mul (continuous_circleMap 0 1))) (shell_den hr hs hne)
  have hb : Continuous b := second_cont _ hr hs hne
  have hd (θ : ℝ) : HasDerivAt a (I*k*a θ + I*s*b θ) θ := by
    have hz : z θ ≠ 0 := by simp [z]
    have hz' : HasDerivAt z (z θ * I) θ := hasDerivAt_circleMap 0 1 θ
    have hp := (hasDerivAt_zpow k _ (Or.inl hz)).comp θ hz'
    have hn : (r:ℂ) - s * z θ ≠ 0 := shell_den hr hs hne θ
    convert hp.div ((hz'.const_mul (s:ℂ)).const_sub (r:ℂ)) hn using 1
    · rfl
    simp only [a,b,Function.comp_apply,zpow_add₀ hz,zpow_one,zpow_sub₀ hz]
    field_simp
    ring
  have hi : Continuous (fun t => I*k*a t) := (continuous_const (y := I*k)).mul ha
  have hj : Continuous (fun t => I*s*b t) := (continuous_const (y := I*s)).mul hb
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ (_ : θ ∈ Set.uIcc (-π) π) => hd θ) ((hi.add hj).intervalIntegrable _ _)
  have hz : z π = z (-π) := by
    simpa only [show -π + 2*π = π by ring] using periodic_circleMap 0 1 (-π)
  have heq : a π = a (-π) := by simp only [a,hz]
  rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,heq,sub_self] at he
  change (∫ θ in (-π)..π, b θ) = -(k:ℂ)/s * (∫ θ in (-π)..π, a θ)
  apply mul_left_cancel₀ (show I*(s:ℂ) ≠ 0 by exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hs.ne'))
  rw [eq_neg_of_add_eq_zero_right he]
  have hsn := ofReal_ne_zero.mpr hs.ne'
  field_simp

end Dust.Clock
