import Ring.SobolevCoords
import Mathlib.Analysis.Convolution
import Mathlib.Algebra.QuadraticDiscriminant

noncomputable section
open MeasureTheory Filter
namespace Dust.Spectral

variable {f g : Plane → ℝ}

lemma weighted_cs (hf : Integrable f) (hn : ∀ᵐ y ∂volume, 0 ≤ f y)
    (h2 : Integrable (fun y => f y * (g y)^2)) (hg : AEStronglyMeasurable g volume) :
    Integrable (fun y => f y * g y) ∧
    (∫ y, f y * g y)^2 ≤ (∫ y, f y) * ∫ y, f y * (g y)^2 := by
  have hi : Integrable (fun y => f y * g y) := by
    apply (hf.add h2).mono' (hf.aestronglyMeasurable.mul hg)
    filter_upwards [hn] with y hy
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hy,Real.norm_eq_abs]
    change f y * |g y| ≤ f y + f y * g y ^ 2
    nlinarith [mul_nonneg hy (show 0 ≤ 1 + g y ^ 2 - |g y| by
      nlinarith [sq_abs (g y),sq_nonneg (|g y|-1)])]
  refine ⟨hi,?_⟩
  have hq (t : ℝ) : 0 ≤ (∫ y, f y) * (t * t) + (2 * ∫ y, f y * g y) * t +
      ∫ y, f y * (g y)^2 := by
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (hf.mul_const _) ((hi.const_mul _).mul_const _),
      ← integral_add (show Integrable (fun y => f y * (t * t) + 2 * (f y * g y) * t)
        volume from (hf.mul_const (t * t)).add ((hi.const_mul 2).mul_const t)) h2]
    apply integral_nonneg_of_ae
    filter_upwards [hn] with y hy
    rw [Pi.zero_apply]
    nlinarith [mul_nonneg hy (sq_nonneg (t + g y))]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

theorem young (hf : Integrable f) (hn : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hg : MemLp g 2 volume) :
    (∀ᵐ x ∂volume, Integrable (fun y => f y * g (x-y))) ∧
    MemLp (fun x => ∫ y, f y * g (x-y)) 2 volume := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hg₂ : Integrable (fun x => (g x)^2) := hg.integrable_sq
  have hi : Integrable (fun p : Plane × Plane => f p.2 * (g (p.1-p.2))^2)
      (volume.prod volume) := hf.convolution_integrand L hg₂
  have hs := hi.prod_right_ae
  have hm (x : Plane) : AEStronglyMeasurable (fun y => g (x-y)) volume :=
    hg.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  constructor
  · filter_upwards [hs] with x hx using (weighted_cs hf hn hx (hm x)).1
  have ha : AEStronglyMeasurable (fun x => ∫ y, f y * g (x-y)) volume :=
    hf.aestronglyMeasurable.convolution L hg.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm ha).mpr
  apply (hi.integral_prod_left.const_mul (∫ y, f y)).mono' (ha.norm.pow 2)
  filter_upwards [hs] with x hx
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs]
  exact (weighted_cs hf hn hx (hm x)).2

end Dust.Spectral
