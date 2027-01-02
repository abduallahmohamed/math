import Ring.SobolevCoords
import Mathlib.Analysis.Fourier.Convolution

noncomputable section
open MeasureTheory FourierTransform Real
open scoped SchwartzMap
namespace Dust.Spectral

variable {a b : Plane → ℂ}

theorem integrable_freqConv (ha : Integrable a) (hb : Integrable b) :
    Integrable (fun x => ∫ y, a y * b (x - y)) :=
  ha.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hb

theorem inv_freqConv (ha : Integrable a) (hb : Integrable b) (p : Plane) :
    𝓕⁻ (fun x => ∫ y, a y * b (x - y)) p = 𝓕⁻ a p * 𝓕⁻ b p := by
  simp only [Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq ha hb (-p)

def freqField (ha : Integrable a) : Field :=
  (ha.toL1 a : Field)

set_option maxHeartbeats 800000 in
theorem inv_freqField_apply (ha : Integrable a) (g : 𝓢(Plane, ℂ)) :
    𝓕⁻ (freqField ha) g = ∫ x, g x • 𝓕⁻ a x := by
  rw [TemperedDistribution.fourierInv_apply, freqField, Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, (𝓕⁻ g) x • a x := by
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toL1] with x hx
      rw [hx]
    _ = _ := by
      have hf : (-innerₗ Plane).flip = -innerₗ Plane := by
        ext x y
        simp [real_inner_comm]
      have ht := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := -innerₗ Plane) (μ := volume) continuous_fourierChar
        continuous_inner.neg g.integrable ha
      rw [hf] at ht
      simpa only [SchwartzMap.fourierInv_coe] using! ht

theorem field_eq_inv_apply {h : Field} (ha : Integrable a) (hh : 𝓕 h = freqField ha)
    (g : 𝓢(Plane, ℂ)) : h g = ∫ x, g x • 𝓕⁻ a x := by
  rw [← inv_freqField_apply ha, ← hh, fourierInv_fourier_eq]

theorem inv_freqConv_apply (ha : Integrable a) (hb : Integrable b) (g : 𝓢(Plane, ℂ)) :
    𝓕⁻ (freqField (integrable_freqConv ha hb)) g =
      ∫ x, g x • (𝓕⁻ a x * 𝓕⁻ b x) := by
  rw [inv_freqField_apply]
  simp only [inv_freqConv ha hb]

open scoped BoundedContinuousFunction

/-- The pointwise product of the bounded continuous representatives has convolution
as its distributional Fourier transform. -/
theorem field_product_rep {h j : Field} (ha : Integrable a) (hb : Integrable b)
    (hh : 𝓕 h = freqField ha) (hj : 𝓕 j = freqField hb) :
    ∃ u v : Plane →ᵇ ℂ, ∀ g : 𝓢(Plane, ℂ),
      h g = (∫ x, g x • u x) ∧ j g = (∫ x, g x • v x) ∧
      𝓕⁻ (freqField (integrable_freqConv ha hb)) g = ∫ x, g x • (u x * v x) := by
  refine ⟨Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr ha).toLp,
    Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr hb).toLp, fun g => ?_⟩
  simp only [Real.Lp.fourierTransformInv_toLp]
  exact ⟨field_eq_inv_apply ha hh g, field_eq_inv_apply hb hj g, inv_freqConv_apply ha hb g⟩

end Dust.Spectral
