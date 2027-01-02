import Ring.SpatialBase
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Dust.Spectral.Spatial

def freqSymbol (v p : Domain) : ℂ :=
  ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) : ℂ) * Complex.I

theorem freqSymbol_sub (v p q : Domain) :
    freqSymbol v (p - q) = freqSymbol v p - freqSymbol v q := by
  simp only [freqSymbol, inner_sub_right, mul_sub, Complex.ofReal_sub, sub_mul]

private theorem conv_ae_int {a b : Domain → ℂ} (ha : Integrable a) (hb : Integrable b) :
    ∀ᵐ p ∂volume, Integrable (fun q => a q * b (p - q)) :=
  ha.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hb

/-- A divergence-free triple transfers the Fourier derivatives through
convolution onto the common factor. -/
theorem freq_cancel (v w z : Domain) {a b c u ux uy uz : Domain → ℂ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) (hu : Integrable u)
    (hx : Integrable ux) (hy : Integrable uy) (hz : Integrable uz)
    (hd : ∀ᵐ p ∂volume, freqSymbol v p * a p + freqSymbol w p * b p +
      freqSymbol z p * c p = 0)
    (hux : ∀ᵐ p ∂volume, ux p = freqSymbol v p * u p)
    (huy : ∀ᵐ p ∂volume, uy p = freqSymbol w p * u p)
    (huz : ∀ᵐ p ∂volume, uz p = freqSymbol z p * u p) :
    ∀ᵐ p ∂volume, freqSymbol v p * (∫ q, a q * u (p-q)) +
      freqSymbol w p * (∫ q, b q * u (p-q)) + freqSymbol z p * (∫ q, c q * u (p-q)) =
      (∫ q, a q * ux (p-q)) + (∫ q, b q * uy (p-q)) + (∫ q, c q * uz (p-q)) := by
  filter_upwards [conv_ae_int ha hu, conv_ae_int hb hu, conv_ae_int hc hu,
    conv_ae_int ha hx, conv_ae_int hb hy, conv_ae_int hc hz] with p hau hbu hcu hax hby hcz
  have h₁ := hau.const_mul (freqSymbol v p)
  have h₂ := hbu.const_mul (freqSymbol w p)
  have h₃ := hcu.const_mul (freqSymbol z p)
  erw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h₁ h₂, ← integral_add (h₁.add h₂) h₃,
    ← integral_add hax hby, ← integral_add (hax.add hby) hcz]
  apply integral_congr_ae
  have hp := (volume.measurePreserving_sub_left p).quasiMeasurePreserving
  filter_upwards [hd, hp.ae hux, hp.ae huy, hp.ae huz] with q hdq hxq hyq hzq
  change ux (p - q) = freqSymbol v (p - q) * u (p - q) at hxq
  change uy (p - q) = freqSymbol w (p - q) * u (p - q) at hyq
  change uz (p - q) = freqSymbol z (p - q) * u (p - q) at hzq
  simp only [Pi.add_apply]
  rw [hxq, hyq, hzq, freqSymbol_sub, freqSymbol_sub, freqSymbol_sub]
  linear_combination u (p - q) * hdq

end Dust.Spectral.Spatial
