import Ring.Young
import Ring.FrequencyWeight

noncomputable section
open MeasureTheory Filter
namespace Dust.Spectral

variable {a b : Plane → ℂ} {s : ℝ}

def freqNorm (s : ℝ) (a : Plane → ℂ) (x : Plane) := weight s x * ‖a x‖

lemma freqNorm_mem (h : MemLp (fun p => weight s p • a p) 2 volume) :
    MemLp (freqNorm s a) 2 volume := by
  unfold freqNorm
  simpa only [norm_smul,Real.norm_of_nonneg (weight_pos s _).le] using h.norm

lemma swap_young {f g : Plane → ℝ} (hf : Integrable f)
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

end Dust.Spectral
