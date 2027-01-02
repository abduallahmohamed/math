import Ring.DivCurl
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Dust.Spectral

def freqSymbol (v p : Plane) : ℂ :=
  ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) : ℂ) * Complex.I

theorem freqSymbol_sub (v p q : Plane) :
    freqSymbol v (p - q) = freqSymbol v p - freqSymbol v q := by
  simp only [freqSymbol, inner_sub_right, mul_sub, Complex.ofReal_sub, sub_mul]

private theorem conv_ae_int {a b : Plane → ℂ} (ha : Integrable a) (hb : Integrable b) :
    ∀ᵐ p ∂volume, Integrable (fun q => a q * b (p - q)) :=
  ha.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hb

theorem freq_cancel (v w : Plane) {a b u ux uy : Plane → ℂ}
    (ha : Integrable a) (hb : Integrable b) (hu : Integrable u)
    (hx : Integrable ux) (hy : Integrable uy)
    (hd : ∀ᵐ p ∂volume, freqSymbol v p * a p + freqSymbol w p * b p = 0)
    (hux : ∀ᵐ p ∂volume, ux p = freqSymbol v p * u p)
    (huy : ∀ᵐ p ∂volume, uy p = freqSymbol w p * u p) :
    ∀ᵐ p ∂volume, freqSymbol v p * (∫ q, a q * u (p-q)) +
      freqSymbol w p * (∫ q, b q * u (p-q)) =
      (∫ q, a q * ux (p-q)) + (∫ q, b q * uy (p-q)) := by
  filter_upwards [conv_ae_int ha hu, conv_ae_int hb hu, conv_ae_int ha hx,
    conv_ae_int hb hy] with p hau hbu hax hby
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hau.const_mul _) (hbu.const_mul _), ← integral_add hax hby]
  apply integral_congr_ae
  have hp := (volume.measurePreserving_sub_left p).quasiMeasurePreserving
  filter_upwards [hd, hp.ae hux, hp.ae huy] with q hdq hxq hyq
  change ux (p - q) = freqSymbol v (p - q) * u (p - q) at hxq
  change uy (p - q) = freqSymbol w (p - q) * u (p - q) at hyq
  rw [hxq, hyq, freqSymbol_sub, freqSymbol_sub]
  linear_combination u (p - q) * hdq

end Dust.Spectral
