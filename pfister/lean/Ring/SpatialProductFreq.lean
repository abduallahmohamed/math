import Ring.SpatialAlgebra

noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
namespace Dust.Spectral.Spatial
variable {s : ℝ}
set_option maxHeartbeats 1200000

def specL (hs : 3/2 < s) := (fourierLift_exists hs).choose

lemma specL_eq (hs : 3/2 < s) (x : Coeff) :
    𝓕 (represent s x) = (specL hs x : Field) :=
  ((fourierLift_exists hs).choose_spec x).symm

lemma l1_int (a : FreqL1) : Integrable (a : Domain → ℂ) :=
  memLp_one_iff_integrable.mp (Lp.memLp a)

def convolutionL (a b : FreqL1) : FreqL1 :=
  (integrable_freqConv (l1_int a) (l1_int b)).toL1 _

lemma convolutionL_ae (a b : FreqL1) :
    (convolutionL a b : Domain → ℂ) =ᵐ[volume] fun x => ∫ y, a y * b (x-y) :=
  (integrable_freqConv (l1_int a) (l1_int b)).coeFn_toL1

theorem product_frequency (hs : 3/2 < s) (x y : Coeff) :
    𝓕 (represent s (strongMul hs x y)) = (convolutionL (specL hs x) (specL hs y) : Field) := by
  have e (v : Coeff) : 𝓕 (represent s v) = freqField (l1_int (specL hs v)) := by
    rw [freqField,Integrable.toL1_coeFn,specL_eq hs]
  have m (v : Coeff) := (frequency_norm (s := s) (l1_int (specL hs v)) (e v)).mp ⟨v,(represented s v _).mp rfl⟩
  have hc := integrable_freqConv (l1_int (specL hs x)) (l1_int (specL hs y))
  have he : 𝓕 (𝓕⁻ (freqField hc)) = freqField hc := fourier_fourierInv_eq _
  obtain ⟨z,hz⟩ := (frequency_norm (s := s) hc he).mpr
    (weighted_young (by linarith) (l1_int (specL hs x)) (l1_int (specL hs y)) (m x) (m y))
  have h : 𝓕 (represent s z) = freqField hc := by rw [(represented s z _).mpr hz,he]
  have ez : strongMul hs x y = z := by
    apply sobolevEmbed_injective hs
    apply BoundedContinuousFunction.ext
    intro p
    rw [strongMul_apply,embed_of_frequency hs z hc h,embed_of_frequency hs x (l1_int (specL hs x)) (e x),
      embed_of_frequency hs y (l1_int (specL hs y)) (e y)]
    exact (inv_freqConv (l1_int _) (l1_int _) p).symm
  rw [ez]
  exact h
end Dust.Spectral.Spatial
