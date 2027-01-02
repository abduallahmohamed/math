import Ring.SobolevAlgebra
import Mathlib.Analysis.Fourier.LpSpace

noncomputable section
open FourierTransform TemperedDistribution MeasureTheory
open scoped SchwartzMap ContDiff
namespace Dust.Spectral

set_option maxHeartbeats 1200000
variable {s : ℝ}

def planeTurn (A : Plane ≃ₗᵢ[ℝ] Plane) : Coeff →L[ℝ] Coeff :=
  let U : Coeff →ₗᵢ[ℝ] Coeff := Lp.compMeasurePreservingₗᵢ ℝ A A.measurePreserving
  ((fourierInvCLM ℂ Coeff).restrictScalars ℝ).comp
    (U.toContinuousLinearMap.comp ((fourierCLM ℂ Coeff).restrictScalars ℝ))

lemma planeTurn_freq (A : Plane ≃ₗᵢ[ℝ] Plane) (x : Coeff) :
    𝓕 (planeTurn A x) = Lp.compMeasurePreserving A A.measurePreserving (𝓕 x) := by
  exact fourier_fourierInv_eq (Lp.compMeasurePreserving A A.measurePreserving (𝓕 x))

theorem planeTurn_norm (A : Plane ≃ₗᵢ[ℝ] Plane) (x : Coeff) :
    ‖planeTurn A x‖ = ‖x‖ := by
  rw [← Lp.norm_fourier_eq (planeTurn A x),planeTurn_freq,Lp.norm_compMeasurePreserving,
    Lp.norm_fourier_eq]

lemma represent_freq_iff (s : ℝ) (x : Coeff) {a : Plane → ℂ} (ha : Integrable a) :
    𝓕 (represent s x) = freqField ha ↔
      (𝓕 x : Coeff) =ᵐ[volume] (fun p => weight s p • a p) := by
  have ht : (fun p => Complex.ofReal (weight (-s) p)).HasTemperateGrowth := by
    unfold weight
    fun_prop
  have hc : Continuous (weight (-s)) :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (-s / 2)).1.continuous
  have heval (g : 𝓢(Plane, ℂ)) :
      𝓕 (represent s x) g = ∫ p, g p • (weight (-s) p • (𝓕 x : Coeff) p) := by
    change 𝓕 (besselPotential Plane ℂ (-s) (x : Field)) g = _
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,Lp.fourier_toTemperedDistribution_eq]
    change smulLeftCLM ℂ (fun p => Complex.ofReal (weight (-s) p)) _ g = _
    rw [smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards with p
    simp [ht,Complex.real_smul,mul_comm,mul_assoc,mul_left_comm]
  have hw (p : Plane) : weight s p * weight (-s) p = 1 := by
    unfold weight
    rw [← Real.rpow_add (by positivity)]
    simp [neg_div]
  constructor
  · intro h
    have he : (fun p => weight (-s) p • (𝓕 x : Coeff) p) =ᵐ[volume] a := by
      apply ae_eq_of_integral_contDiff_smul_eq
      · exact ((Lp.memLp (𝓕 x : Coeff)).locallyIntegrable (by norm_num)).continuous_smul hc
      · exact ha.locallyIntegrable
      intro g hg hgc
      have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
      have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
      have he := heval (hg₁.toSchwartzMap hg₂)
      rw [h,freqField,Lp.toTemperedDistribution_apply] at he
      simp [Complex.real_smul] at he ⊢
      rw [← he]
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toL1] with p hp
      exact congrArg (fun z => (g p:ℂ) * z) hp
    filter_upwards [he] with p hp
    rw [← hp,smul_smul,hw,one_smul]
  · intro h
    ext1 g
    rw [heval,freqField,Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toL1,h] with p hp ht'
    rw [hp,ht',smul_smul,mul_comm,hw,one_smul]

theorem planeTurn_apply (hs : 1 < s) (A : Plane ≃ₗᵢ[ℝ] Plane) (x : Coeff) (p : Plane) :
    sobolevEmbed hs (planeTurn A x) p = sobolevEmbed hs x (A p) := by
  obtain ⟨a,ha,hx,_⟩ := embed_witness hs x
  have hi : Integrable (a ∘ A) :=
    (A.measurePreserving.integrable_comp ha.aestronglyMeasurable).mpr ha
  have he : 𝓕 (represent s (planeTurn A x)) = freqField hi := by
    rw [represent_freq_iff,planeTurn_freq]
    apply (Lp.coeFn_compMeasurePreserving _ A.measurePreserving).trans
    filter_upwards [A.measurePreserving.quasiMeasurePreserving.ae
      ((represent_freq_iff s x ha).mp hx)] with y hy
    simpa [weight] using hy
  rw [embed_of_frequency hs _ hi he,embed_of_frequency hs _ ha hx]
  exact Real.fourierInv_comp_linearIsometry A a p

end Dust.Spectral
