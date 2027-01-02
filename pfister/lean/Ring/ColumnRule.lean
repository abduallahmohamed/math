import Ring.ProductFrequency
import Ring.FreqCancel
import Ring.DerivativeFreq

noncomputable section
open MeasureTheory FourierTransform TemperedDistribution LineDeriv
namespace Dust.Spectral
set_option maxHeartbeats 1200000

theorem column_rule {s : ℝ} (hs : 1 < s) (v w : Plane) (a b u ux uy : Coeff)
    (hd : ∂_{v} (represent s a) + ∂_{w} (represent s b) = 0)
    (hx : ∂_{v} (represent s u) = represent s ux)
    (hy : ∂_{w} (represent s u) = represent s uy) :
    ∂_{v} (represent s (strongMul hs a u)) + ∂_{w} (represent s (strongMul hs b u)) =
      represent s (strongMul hs a ux + strongMul hs b uy) := by
  let A := specL hs a
  let B := specL hs b
  let U := specL hs u
  let X := specL hs ux
  let Y := specL hs uy
  have d := (deriv_freq_pair (specL_eq hs a) (specL_eq hs b) v w (g := 0)).mp
    (by rw [hd]; simp; exact (map_zero (Lp.toTemperedDistributionCLM ℂ (volume : Measure Plane) 1)).symm)
  have hd' : ∀ᵐ p ∂volume, freqSymbol v p * A p + freqSymbol w p * B p = 0 := by
    filter_upwards [d,Lp.coeFn_zero ℂ 1 (volume : Measure Plane)] with p hp he
    exact hp.symm.trans he
  have x := deriv_freq (specL_eq hs u) v (g := X) (by rw [hx]; exact specL_eq hs ux)
  have y := deriv_freq (specL_eq hs u) w (g := Y) (by rw [hy]; exact specL_eq hs uy)
  have hc := freq_cancel v w (l1_int A) (l1_int B) (l1_int U) (l1_int X) (l1_int Y) hd' x y
  have e : 𝓕 (∂_{v} (represent s (strongMul hs a u)) +
      ∂_{w} (represent s (strongMul hs b u))) =
      ((convolutionL A X + convolutionL B Y : FreqL1) : Field) := by
    apply (deriv_freq_pair (product_frequency hs a u) (product_frequency hs b u) v w).mpr
    filter_upwards [hc,convolutionL_ae A U,convolutionL_ae B U,convolutionL_ae A X,
      convolutionL_ae B Y,Lp.coeFn_add (convolutionL A X) (convolutionL B Y)]
      with p hp hau hbu hax hby he
    change _ = freqSymbol v p * convolutionL A U p + freqSymbol w p * convolutionL B U p
    rw [he,Pi.add_apply,hau,hbu,hax,hby,hp]
  apply (Function.LeftInverse.injective (show Function.LeftInverse (𝓕⁻ : Field → Field) (𝓕 : Field → Field) from fourierInv_fourier_eq))
  rw [e,map_add, show ∀ f g : Field, 𝓕 (f + g) = 𝓕 f + 𝓕 g from map_add (fourierCLM ℂ Field),product_frequency hs a ux,product_frequency hs b uy]
  exact map_add (Lp.toTemperedDistributionCLM ℂ (volume : Measure Plane) 1) _ _

end Dust.Spectral
