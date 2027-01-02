import Ring.SpatialProductFreq
import Ring.SpatialCancel
import Ring.SpatialDerivativeFreq
import Ring.SpatialProductCompat
import Ring.SpatialSolve

noncomputable section
open MeasureTheory FourierTransform TemperedDistribution LineDeriv
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1900000

theorem column_rule {s : ℝ} (hs : 3/2 < s) (v w z : Domain) (a b c u ux uy uz : Coeff)
    (hd : ∂_{v} (represent s a) + ∂_{w} (represent s b) + ∂_{z} (represent s c) = 0)
    (hx : ∂_{v} (represent s u) = represent s ux)
    (hy : ∂_{w} (represent s u) = represent s uy)
    (hz : ∂_{z} (represent s u) = represent s uz) :
    ∂_{v} (represent s (strongMul hs a u)) + ∂_{w} (represent s (strongMul hs b u)) +
      ∂_{z} (represent s (strongMul hs c u)) =
      represent s (strongMul hs a ux + strongMul hs b uy + strongMul hs c uz) := by
  let A := specL hs a
  let B := specL hs b
  let C := specL hs c
  let U := specL hs u
  let X := specL hs ux
  let Y := specL hs uy
  let Z := specL hs uz
  have d := (deriv_freq_triple (specL_eq hs a) (specL_eq hs b) (specL_eq hs c) v w z (g := 0)).mp
    (by rw [hd]; simp; exact (map_zero (Lp.toTemperedDistributionCLM ℂ (volume : Measure Domain) 1)).symm)
  have hd' : ∀ᵐ p ∂volume, freqSymbol v p * A p + freqSymbol w p * B p + freqSymbol z p * C p = 0 := by
    filter_upwards [d,Lp.coeFn_zero ℂ 1 (volume : Measure Domain)] with p hp he
    exact hp.symm.trans he
  have x := deriv_freq (specL_eq hs u) v (g := X) (by rw [hx]; exact specL_eq hs ux)
  have y := deriv_freq (specL_eq hs u) w (g := Y) (by rw [hy]; exact specL_eq hs uy)
  have t := deriv_freq (specL_eq hs u) z (g := Z) (by rw [hz]; exact specL_eq hs uz)
  have hc := freq_cancel v w z (l1_int A) (l1_int B) (l1_int C) (l1_int U)
    (l1_int X) (l1_int Y) (l1_int Z) hd' x y t
  have e : 𝓕 (∂_{v} (represent s (strongMul hs a u)) +
      ∂_{w} (represent s (strongMul hs b u)) + ∂_{z} (represent s (strongMul hs c u))) =
      ((convolutionL A X + convolutionL B Y + convolutionL C Z : FreqL1) : Field) := by
    apply (deriv_freq_triple (product_frequency hs a u) (product_frequency hs b u)
      (product_frequency hs c u) v w z).mpr
    filter_upwards [hc,convolutionL_ae A U,convolutionL_ae B U,convolutionL_ae C U,
      convolutionL_ae A X,convolutionL_ae B Y,convolutionL_ae C Z,
      Lp.coeFn_add (convolutionL A X) (convolutionL B Y),
      Lp.coeFn_add (convolutionL A X + convolutionL B Y) (convolutionL C Z)]
      with p hp hau hbu hcu hax hby hcz he hf
    change _ = freqSymbol v p * convolutionL A U p + freqSymbol w p * convolutionL B U p +
      freqSymbol z p * convolutionL C U p
    rw [hf,Pi.add_apply,he,Pi.add_apply,hau,hbu,hcu,hax,hby,hcz,hp]
  apply (Function.LeftInverse.injective (show Function.LeftInverse (𝓕⁻ : Field → Field)
    (𝓕 : Field → Field) from fourierInv_fourier_eq))
  have add : ∀ f g : Field, 𝓕 (f + g) = 𝓕 f + 𝓕 g := map_add (fourierCLM ℂ Field)
  rw [e,map_add,map_add,add,add,product_frequency hs a ux,product_frequency hs b uy,
    product_frequency hs c uz]
  let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Domain) 1
  exact (map_add L (convolutionL A X + convolutionL B Y) (convolutionL C Z)).trans
    (congrArg (· + L (convolutionL C Z)) (map_add L _ _))

end Dust.Spectral.Spatial
