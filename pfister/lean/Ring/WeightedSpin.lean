import Ring.Spin
open MeasureTheory Set
noncomputable section
namespace Dust.Spin
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]

theorem weighted_mean {w : A → ℝ} {f : A × A → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < μ (Function.support w))
    (hp : ∀ᵐ p ∂μ.prod μ, 0 < f p + f p.swap)
    (hi : Integrable (fun p => w p.1 * (w p.2 * f p)) (μ.prod μ)) :
    0 < ∫ p, w p.1 * (w p.2 * f p) ∂μ.prod μ := by
  let g := fun p : A × A => w p.1 * (w p.2 * f p)
  have h : Integrable g (μ.prod μ) := hi
  have eq (p : A × A) : (g + g ∘ Prod.swap) p = w p.1 * w p.2 * (f p + f p.swap) := by
    simp [g]
    ring
  have hn : 0 ≤ᵐ[μ.prod μ] g + g ∘ Prod.swap := by
    filter_upwards [hp] with p hpos
    rw [eq]
    exact mul_nonneg (mul_nonneg (hw _) (hw _)) hpos.le
  have hsub : Function.support w ×ˢ Function.support w ≤ᵐ[μ.prod μ]
      Function.support (g + g ∘ Prod.swap) := by
    filter_upwards [hp] with p hpos
    intro hmem
    exact Function.mem_support.mpr (by
      rw [eq]
      exact mul_ne_zero (mul_ne_zero hmem.1 hmem.2) hpos.ne')
  have hs := (integral_pos_iff_support_of_nonneg_ae hn (h.add h.swap)).mpr
    (lt_of_lt_of_le (by rw [Measure.prod_prod]; exact pos_iff_ne_zero.mpr (mul_ne_zero hm.ne' hm.ne')) (measure_mono_ae hsub))
  simp only [Pi.add_apply] at hs
  rw [integral_add h h.swap] at hs
  have hswap : (∫ p, (g ∘ Prod.swap) p ∂μ.prod μ) = ∫ p, g p ∂μ.prod μ :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding g
  rw [hswap] at hs
  change 0 < ∫ p, g p ∂μ.prod μ
  linarith
end Dust.Spin
