import Ring.SpatialBase
import Mathlib.Analysis.Convolution
import Mathlib.Algebra.QuadraticDiscriminant

/-! Weighted Young estimates on the three-dimensional frequency space. -/
noncomputable section
open MeasureTheory Filter
namespace Dust.Spectral.Spatial

section
variable {f g : Domain → ℝ}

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
  have hi : Integrable (fun p : Domain × Domain => f p.2 * (g (p.1-p.2))^2)
      (volume.prod volume) := hf.convolution_integrand L hg₂
  have hs := hi.prod_right_ae
  have hm (x : Domain) : AEStronglyMeasurable (fun y => g (x-y)) volume :=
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
end

section
def weight (s : ℝ) (p : Domain) := (1 + ‖p‖ ^ 2) ^ (s/2)

theorem weight_pos (s : ℝ) (p : Domain) : 0 < weight s p := by
  unfold weight
  positivity

theorem weight_measurable (s : ℝ) : Measurable (weight s) := by
  unfold weight
  fun_prop

theorem weight_add {s : ℝ} (hs : 0 ≤ s) (x y : Domain) :
    weight s x ≤ (4:ℝ)^(s/2) * (weight s y + weight s (x-y)) := by
  have ht : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by simpa using norm_add_le y (x-y)
  have h (p : Domain) (hp : ‖x‖ ≤ 2*‖p‖) :
      weight s x ≤ (4:ℝ)^(s/2) * weight s p := by
    unfold weight
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    nlinarith [sq_le_sq₀ (norm_nonneg x) (show 0 ≤ 2*‖p‖ by positivity) |>.mpr hp]
  rcases le_total ‖x-y‖ ‖y‖ with hle|hle
  · exact (h y (by linarith)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (weight_pos s (x-y)).le) (by positivity))
  · exact (h (x-y) (by linarith)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (weight_pos s y).le) (by positivity))
end

section
variable {a b : Domain → ℂ} {s : ℝ}

def freqNorm (s : ℝ) (a : Domain → ℂ) (x : Domain) := weight s x * ‖a x‖

lemma freqNorm_mem (h : MemLp (fun p => weight s p • a p) 2 volume) :
    MemLp (freqNorm s a) 2 volume := by
  unfold freqNorm
  simpa only [norm_smul,Real.norm_of_nonneg (weight_pos s _).le] using h.norm

lemma swap_young {f g : Domain → ℝ} (hf : Integrable f)
    (hn : ∀ᵐ y ∂volume, 0 ≤ f y) (hg : MemLp g 2 volume) :
    (∀ᵐ x ∂volume, Integrable (fun y => g y * f (x-y))) ∧
    MemLp (fun x => ∫ y, g y * f (x-y)) 2 volume := by
  obtain ⟨hi,hm⟩ := young hf hn hg
  constructor
  · filter_upwards [hi] with x hx
    have ht := (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hx
    simpa only [Function.comp_def,sub_sub_cancel,mul_comm] using ht
  · apply hm.ae_eq
    filter_upwards with x
    rw [← integral_sub_left_eq_self (fun y => f y * g (x-y)) volume x]
    simp only [sub_sub_cancel,mul_comm]

theorem weighted_young (hs : 0 ≤ s) (ha : Integrable a) (hb : Integrable b)
    (hA : MemLp (fun p => weight s p • a p) 2 volume)
    (hB : MemLp (fun p => weight s p • b p) 2 volume) :
    MemLp (fun x => weight s x • (∫ y, a y * b (x-y))) 2 volume := by
  obtain ⟨hi,hm⟩ := swap_young hb.norm (ae_of_all _ (fun _ => norm_nonneg _)) (freqNorm_mem hA)
  obtain ⟨hj,hn⟩ := young ha.norm (ae_of_all _ (fun _ => norm_nonneg _)) (freqNorm_mem hB)
  have hc := (hm.add hn).const_mul ((4:ℝ)^(s/2))
  apply hc.mono' ((weight_measurable s).aestronglyMeasurable.smul
    (ha.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ) hb.aestronglyMeasurable))
  filter_upwards [hi,hj] with x hx hy
  simp only [Pi.add_apply]
  change ‖weight s x • (∫ y, a y * b (x-y))‖ ≤ _
  rw [← integral_smul, ← integral_add hx hy, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hx.add hy).const_mul _)
  filter_upwards with y
  simp only [norm_smul,Real.norm_of_nonneg (weight_pos s x).le,norm_mul,Pi.add_apply,freqNorm]
  exact (mul_le_mul_of_nonneg_right (weight_add hs x y)
    (mul_nonneg (norm_nonneg (a y)) (norm_nonneg (b (x-y))))).trans_eq (by ring)
end

end Dust.Spectral.Spatial
