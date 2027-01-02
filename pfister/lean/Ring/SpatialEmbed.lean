import Ring.SpatialBase
import Ring.GraphLift

noncomputable section
open MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap BoundedContinuousFunction ContDiff RealInnerProductSpace
namespace Dust.Spectral.Spatial

abbrev FreqL1 := Lp ℂ 1 (volume : Measure Domain)

set_option maxHeartbeats 1600000

/-- Fourier coordinates of Hˢ lie continuously in L¹ when s > dim(Domain)/2. -/
theorem fourierLift_exists {s : ℝ} (hs : 3 / 2 < s) :
    ∃ T : Coeff →L[ℝ] FreqL1, ∀ x, (T x : Field) = 𝓕 (represent s x) := by
  apply graph_lift ((Lp.toTemperedDistributionCLM ℂ (volume : Measure Domain) 1).restrictScalars ℝ)
    _ (((fourierCLM ℂ Field).restrictScalars ℝ).comp (represent s))
  · intro x
    have hf : MemSobolev s 2 (represent s x) := ⟨x,(represented s x _).mp rfl⟩
    obtain ⟨a,ha⟩ := hf.fourier_memL1 (by simp [Domain]; linarith)
    exact ⟨a,ha.symm⟩
  · have hinj := LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure Domain)) (p := 1))
    exact hinj

def sobolevEmbed {s : ℝ} (hs : 3 / 2 < s) : Coeff →L[ℝ] (Domain →ᵇ ℂ) :=
  ((Real.Lp.fourierTransformInvCLM Domain ℂ).restrictScalars ℝ).comp
    (fourierLift_exists hs).choose

theorem integral_inv_swap (φ : 𝓢(Domain, ℂ)) (a : FreqL1) :
    ∫ x, 𝓕⁻ φ x • a x = ∫ x, φ x • 𝓕⁻ (a : Domain → ℂ) x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (L := -innerₗ Domain)
    Real.continuous_fourierChar continuous_inner.neg (φ.integrable (μ := volume))
    (memLp_one_iff_integrable.mp (Lp.memLp a))
  have hflip : (-innerₗ Domain).flip = -innerₗ Domain := by
    ext x y
    simp [real_inner_comm]
  rw [hflip] at h
  rw [SchwartzMap.fourierInv_coe]
  exact h

theorem inverse_ae {a : FreqL1} {f : Coeff} (h : 𝓕 (f : Field) = (a : Field)) :
    (f : Domain → ℂ) =ᵐ[volume] (Real.Lp.fourierTransformInv a : Domain → ℂ) := by
  have hf : (f : Field) = 𝓕⁻ (a : Field) := by rw [← h, fourierInv_fourier_eq]
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp f).locallyIntegrable (by norm_num))
    (Real.Lp.fourierTransformInv a).continuous.locallyIntegrable
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  calc
    _ = (f : Field) φ := by simp [φ]
    _ = ∫ x, 𝓕⁻ φ x • a x := by rw [hf, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply]
    _ = _ := by rw [integral_inv_swap, Real.Lp.coe_fourierTransformInv]; simp [φ]

theorem sobolevEmbed_ae {s : ℝ} (hs : 3 / 2 < s) (x f : Coeff) (h : represent s x = (f : Field)) :
    (f : Domain → ℂ) =ᵐ[volume] (sobolevEmbed hs x : Domain → ℂ) := by
  have ha := (fourierLift_exists hs).choose_spec x
  rw [h] at ha
  change (f : Domain → ℂ) =ᵐ[volume]
    (Real.Lp.fourierTransformInvCLM Domain ℂ ((fourierLift_exists hs).choose x) : Domain → ℂ)
  rw [Real.Lp.fourierTransformInvCLM_apply]
  exact inverse_ae ha.symm

theorem sobolevEmbed_represents {s : ℝ} (hs : 3 / 2 < s) (x : Coeff) :
    ∃ f : Coeff, represent s x = (f : Field) ∧
      (f : Domain → ℂ) =ᵐ[volume] (sobolevEmbed hs x : Domain → ℂ) := by
  have hf : MemSobolev s 2 (represent s x) := ⟨x,(represented s x _).mp rfl⟩
  obtain ⟨f,h⟩ := memSobolev_zero_iff.mp (hf.mono (by linarith))
  exact ⟨f,h,sobolevEmbed_ae hs x f h⟩

theorem sobolevEmbed_injective {s : ℝ} (hs : 3 / 2 < s) : Function.Injective (sobolevEmbed hs) := by
  intro x y h
  obtain ⟨f,hf,ef⟩ := sobolevEmbed_represents hs x
  obtain ⟨g,hg,eg⟩ := sobolevEmbed_represents hs y
  rw [h] at ef
  have e : f = g := Lp.ext (ef.trans eg.symm)
  exact represent_injective s (hf.trans (e ▸ hg.symm))

end Dust.Spectral.Spatial
