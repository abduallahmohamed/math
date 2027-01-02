import Ring.ShiftProduct
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f g : Space → ℝ}

theorem partial_continuous (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    Continuous (partialD j.succ f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem shifted_parts (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (j : Fin 3) (a : Space) :
    (∫ x, f (x+a) * partialD j.succ g x) =
      -(∫ x, g (x + -a) * partialD j.succ f x) := by
  let u := fun x => f (x+a)
  have hu : ContDiff ℝ 1 u := hf.comp (contDiff_id.add contDiff_const)
  have h₁ : Integrable (fun x => partialD j.succ u x * g x) :=
    ((partial_continuous hu j).mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h₂ : Integrable (fun x => u x * partialD j.succ g x) :=
    (hu.continuous.mul (partial_continuous hg j)).integrable_of_hasCompactSupport
      (test_partial_compact hs j).mul_left
  have h₃ : Integrable (fun x => u x * g x) :=
    (hu.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u) (g := g) (v := axisStep j) h₁ h₂ h₃ (fun x _ => hu.differentiable one_ne_zero x)
      (fun x _ => hg.differentiable one_ne_zero x)
  refine h.trans (congrArg Neg.neg ?_)
  rw [← integral_add_right_eq_self (fun x => g (x + -a) * partialD j.succ f x) a]
  apply integral_congr_ae
  filter_upwards with x
  have he : fderiv ℝ u x = fderiv ℝ f (x+a) :=
    (((hf.differentiable one_ne_zero (x+a)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const a))).fderiv
  rw [he,add_neg_cancel_right,mul_comm]
  rfl

theorem physical_curl (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (i j : Fin 3) :
    (∫ x, partialD i.succ f x * partialD j.succ g x) =
    (∫ x, partialD j.succ f x * partialD i.succ g x) := by
  have h := shift_product_deriv hf (partial_continuous hg j)
    (Or.inr (test_partial_compact hs j)) (axisStep i)
  have k := (shift_product_deriv hg (partial_continuous hf j) (Or.inl hs) (-axisStep i)).neg
  have he : (fun t : ℝ => ∫ x, f (x + t • axisStep i) * partialD j.succ g x) =
      (fun t : ℝ => -(∫ x, g (x + t • -axisStep i) * partialD j.succ f x)) := by
    funext t
    rw [smul_neg,shifted_parts hf hg hs]
  rw [he] at h
  have e := h.unique k
  simp only [map_neg,neg_mul,integral_neg,neg_neg] at e
  exact e.trans (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))

end Dust.Spectral
