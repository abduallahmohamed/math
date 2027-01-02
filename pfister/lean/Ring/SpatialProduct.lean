import Ring.SpatialBase
import Mathlib.Analysis.Fourier.Convolution

noncomputable section
open FourierTransform TemperedDistribution MeasureTheory
open scoped SchwartzMap ContDiff
namespace Dust.Spectral.Spatial

set_option maxHeartbeats 1200000 in
/-- For an integrable frequency representative, Sobolev membership amounts to
square integrability after multiplication by the Bessel weight. -/
theorem frequency_norm {s : ℝ} {f : Field} {a : Domain → ℂ} (ha : Integrable a)
    (hf : 𝓕 f = (ha.toL1 a : Field)) :
    MemSobolev s 2 f ↔ MemLp (fun x => ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) • a x) 2 volume := by
  let w := fun x : Domain => ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)
  have ht : (fun x => Complex.ofReal (w x)).HasTemperateGrowth := by unfold w; fun_prop
  have hc : Continuous w := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Domain (s / 2)).1.continuous
  rw [memSobolev_iff_exists_smulLeftCLM_fourier, hf]
  have heval (g : 𝓢(Domain, ℂ)) :
        smulLeftCLM ℂ (fun x => Complex.ofReal (w x)) (ha.toL1 a : Field) g =
          ∫ x, g x • (w x • a x) := by
    rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toL1] with x hx
    rw [hx]
    simp [ht, Complex.real_smul, mul_comm, mul_assoc]
  constructor
  · rintro ⟨v, hv⟩
    have he : (fun x => w x • a x) =ᵐ[volume] v := by
      apply ae_eq_of_integral_contDiff_smul_eq
      · exact ha.locallyIntegrable.continuous_smul hc
      · exact (Lp.memLp v).locallyIntegrable (by norm_num)
      · intro g hg hgc
        have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
        have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
        have h := heval (hg₁.toSchwartzMap hg₂)
        rw [hv, Lp.toTemperedDistribution_apply] at h
        simpa [Complex.real_smul] using h.symm
    exact (Lp.memLp v).ae_eq he.symm
  · intro hm
    refine ⟨hm.toLp _, ?_⟩
    ext1 g
    rw [heval, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]

open Real


variable {a b : Domain → ℂ}

theorem integrable_freqConv (ha : Integrable a) (hb : Integrable b) :
    Integrable (fun x => ∫ y, a y * b (x - y)) :=
  ha.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hb

theorem inv_freqConv (ha : Integrable a) (hb : Integrable b) (p : Domain) :
    𝓕⁻ (fun x => ∫ y, a y * b (x - y)) p = 𝓕⁻ a p * 𝓕⁻ b p := by
  simp only [Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq ha hb (-p)

def freqField (ha : Integrable a) : Field :=
  (ha.toL1 a : Field)

set_option maxHeartbeats 800000 in
theorem inv_freqField_apply (ha : Integrable a) (g : 𝓢(Domain, ℂ)) :
    𝓕⁻ (freqField ha) g = ∫ x, g x • 𝓕⁻ a x := by
  rw [TemperedDistribution.fourierInv_apply, freqField, Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, (𝓕⁻ g) x • a x := by
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toL1] with x hx
      rw [hx]
    _ = _ := by
      have hf : (-innerₗ Domain).flip = -innerₗ Domain := by
        ext x y
        simp [real_inner_comm]
      have ht := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := -innerₗ Domain) (μ := volume) continuous_fourierChar
        continuous_inner.neg g.integrable ha
      rw [hf] at ht
      simpa only [SchwartzMap.fourierInv_coe] using! ht

theorem field_eq_inv_apply {h : Field} (ha : Integrable a) (hh : 𝓕 h = freqField ha)
    (g : 𝓢(Domain, ℂ)) : h g = ∫ x, g x • 𝓕⁻ a x := by
  rw [← inv_freqField_apply ha, ← hh, fourierInv_fourier_eq]

theorem inv_freqConv_apply (ha : Integrable a) (hb : Integrable b) (g : 𝓢(Domain, ℂ)) :
    𝓕⁻ (freqField (integrable_freqConv ha hb)) g =
      ∫ x, g x • (𝓕⁻ a x * 𝓕⁻ b x) := by
  rw [inv_freqField_apply]
  simp only [inv_freqConv ha hb]

open scoped BoundedContinuousFunction

/-- The pointwise product of the bounded continuous representatives has convolution
as its distributional Fourier transform. -/
theorem field_product_rep {h j : Field} (ha : Integrable a) (hb : Integrable b)
    (hh : 𝓕 h = freqField ha) (hj : 𝓕 j = freqField hb) :
    ∃ u v : Domain →ᵇ ℂ, ∀ g : 𝓢(Domain, ℂ),
      h g = (∫ x, g x • u x) ∧ j g = (∫ x, g x • v x) ∧
      𝓕⁻ (freqField (integrable_freqConv ha hb)) g = ∫ x, g x • (u x * v x) := by
  refine ⟨Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr ha).toLp,
    Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr hb).toLp, fun g => ?_⟩
  simp only [Real.Lp.fourierTransformInv_toLp]
  exact ⟨field_eq_inv_apply ha hh g, field_eq_inv_apply hb hj g, inv_freqConv_apply ha hb g⟩

end Dust.Spectral.Spatial
