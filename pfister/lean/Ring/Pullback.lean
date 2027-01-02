import Ring.Density

noncomputable section
open Set MeasureTheory
namespace Dust.Finite

variable {s : Set XY} {X Y : XY → XY} {ψ : XY → ℝ}

theorem pullback_derivative (hl : Function.LeftInverse Y X)
    (hy : ContDiff ℝ 1 Y) (hψ : ContDiff ℝ 1 ψ) (p : XY) :
    fderiv ℝ (ψ ∘ Y) (X p) =
      (fderiv ℝ ψ p).comp (fderiv ℝ Y (X p)) := by
  rw [fderiv_comp (X p) (hψ.differentiable one_ne_zero _) (hy.differentiable one_ne_zero _), hl p]

/-- A test supported in the label region yields a test supported in the physical image. -/
theorem pullback_support (hr : Function.RightInverse Y X)
    (hy : ContDiff ℝ 1 Y) (hψ : ContDiff ℝ 1 ψ)
    (hzero : ∀ p ∉ s, ψ p = 0) :
    ContDiff ℝ 1 (ψ ∘ Y) ∧ ∀ q ∉ X '' s, (ψ ∘ Y) q = 0 := by
  refine ⟨hψ.comp hy, fun q hq => hzero (Y q) ?_⟩
  exact fun hp => hq ⟨Y q, hp, hr q⟩

/-- The transformed force is multiplied by the inverse derivative and the volume factor. -/
theorem pullback_field (hs : MeasurableSet s) (hl : Function.LeftInverse Y X)
    (hx : ContDiff ℝ 1 X) (hy : ContDiff ℝ 1 Y) (hψ : ContDiff ℝ 1 ψ)
    (U V : XY → ℝ) :
    (∫ q in X '' s, U q * fderiv ℝ (ψ ∘ Y) q (1,0) +
      V q * fderiv ℝ (ψ ∘ Y) q (0,1)) =
    ∫ p in s, |(fderiv ℝ X p).det| *
      (U (X p) * fderiv ℝ ψ p (fderiv ℝ Y (X p) (1,0)) +
       V (X p) * fderiv ℝ ψ p (fderiv ℝ Y (X p) (0,1))) := by
  have ha : ∀ p ∈ s, HasFDerivWithinAt X (fderiv ℝ X p) s p :=
    fun p _ => (hx.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs ha hl.injective.injOn]
  simp only [pullback_derivative hl hy hψ, ContinuousLinearMap.comp_apply, smul_eq_mul]

theorem pullback_global (hl : Function.LeftInverse Y X) (hr : Function.RightInverse Y X)
    (hx : ContDiff ℝ 1 X) (hy : ContDiff ℝ 1 Y) (hψ : ContDiff ℝ 1 ψ)
    (U V : XY → ℝ) :
    (∫ q, U q * fderiv ℝ (ψ ∘ Y) q (1,0) +
      V q * fderiv ℝ (ψ ∘ Y) q (0,1)) =
    ∫ p, |(fderiv ℝ X p).det| *
      (U (X p) * fderiv ℝ ψ p (fderiv ℝ Y (X p) (1,0)) +
       V (X p) * fderiv ℝ ψ p (fderiv ℝ Y (X p) (0,1))) := by
  simpa only [image_univ, hr.surjective.range_eq, setIntegral_univ] using
    pullback_field MeasurableSet.univ hl hx hy hψ U V

theorem pullback_source {w : XY → ℝ} (hs : MeasurableSet s)
    (hw : Measurable w) (hp : ∀ p ∈ s, 0 ≤ w p)
    (hl : Function.LeftInverse Y X) (hx : ContDiff ℝ 1 X)
    (hj : ∀ p ∈ s, 0 < (fderiv ℝ X p).det) (ψ : XY → ℝ) :
    (∫ q in X '' s, mappedWeight s X (fderiv ℝ X) w q * (ψ ∘ Y) q) =
      ∫ p in s, w p * ψ p := by
  have ha : ∀ p ∈ s, HasFDerivWithinAt X (fderiv ℝ X p) s p :=
    fun p _ => (hx.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt
  rw [← density_transport hs hw hp ha hl.injective.injOn hj, ← label_integral hs hw hp ψ]
  simp only [Function.comp_apply, hl _]

/-- Transport a weak equation on a physical test region back to labels. The test
region t may extend beyond the labels carrying mass in s. -/
theorem pullback_weak {w : XY → ℝ} {t : Set XY} {R c : ℝ} {U V : XY → ℝ}
    (hs : MeasurableSet s) (hw : Measurable w) (hp : ∀ p ∈ s, 0 ≤ w p)
    (hl : Function.LeftInverse Y X) (hr : Function.RightInverse Y X)
    (hx : ContDiff ℝ 1 X) (hy : ContDiff ℝ 1 Y)
    (hj : ∀ p ∈ s, 0 < (fderiv ℝ X p).det)
    (ht : ∀ p ∈ t, (X p).1^2 + (X p).2^2 < R^2)
    (heq : ∀ f : XY → ℝ, ContDiff ℝ 1 f → (∀ q, R^2 ≤ q.1^2 + q.2^2 → f q = 0) →
      (∫ q, U q * fderiv ℝ f q (1,0) + V q * fderiv ℝ f q (0,1)) =
        c * ∫ q in X '' s, mappedWeight s X (fderiv ℝ X) w q * f q)
    (hψ : ContDiff ℝ 1 ψ) (hzero : ∀ p ∉ t, ψ p = 0) :
    (∫ p, |(fderiv ℝ X p).det| *
      (U (X p) * fderiv ℝ ψ p (fderiv ℝ Y (X p) (1,0)) +
       V (X p) * fderiv ℝ ψ p (fderiv ℝ Y (X p) (0,1)))) =
       c * ∫ p in s, w p * ψ p := by
  obtain ⟨hf, hz⟩ := pullback_support hr hy hψ hzero
  rw [← pullback_global hl hr hx hy hψ, ← pullback_source hs hw hp hl hx hj ψ]
  apply heq _ hf
  intro q hq
  apply hz
  rintro ⟨p, hp', rfl⟩
  exact (ht p hp').not_ge hq

end Dust.Finite

#print axioms Dust.Finite.pullback_global
#print axioms Dust.Finite.pullback_source
#print axioms Dust.Finite.pullback_weak
