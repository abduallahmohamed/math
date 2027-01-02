import Ring.PlaneLocalRep
import Ring.SmoothCoord
import Ring.SobolevAlgebra

noncomputable section
open Dust.Finite MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ComplexConjugate ContDiff
namespace Dust.Spectral
variable {s : ℝ}

private def besselTest (s : ℝ) (f : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun x : Plane => ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)) f

private theorem test_embed (hs : 1 < s) (f : 𝓢(Plane, ℂ)) (p : Plane) :
    sobolevEmbed hs (f.toLp 2 volume) p = besselTest s f p := by
  let g := besselTest s f
  have h : represent s (f.toLp 2 volume) = ((g.toLp 2 volume : Coeff) : Field) := by
    change besselPotential Plane ℂ (-s) ((f.toLp 2 volume : Coeff) : Field) = _
    rw [besselPotential,Lp.toTemperedDistribution_toLp_eq,Lp.toTemperedDistribution_toLp_eq,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop)]
    congr 1
    exact SchwartzMap.fourierMultiplierCLM_ofReal ℂ
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (-s/2)) f
  have ha : (sobolevEmbed hs (f.toLp 2 volume) : Plane → ℂ) =ᵐ[volume] g :=
    (sobolevEmbed_ae hs _ _ h).symm.trans (g.coeFn_toLp two_ne_zero volume)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed hs _).continuous
    g.continuous).mp ha) p

private theorem fourier_conjugate (f : Plane → ℂ) (p : Plane) :
    𝓕 (fun x => conj (f x)) p = conj (𝓕⁻ f p) := by
  rw [Real.fourier_eq',Real.fourierInv_eq',← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [smul_eq_mul,← Complex.exp_conj,map_ofNat]

private def testConj (f : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  f.postcompCLM Complex.conjCLE.toContinuousLinearMap

private theorem bessel_conjugate (s : ℝ) (f : 𝓢(Plane, ℂ)) (p : Plane) :
    besselTest s (testConj f) p = conj (besselTest s f p) := by
  let m := fun x : Plane => ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)
  have hm := Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (-s/2)
  let g := fun x => m x • 𝓕 (f : Plane → ℂ) x
  have h (x : Plane) :
      m x • 𝓕 (testConj f : Plane → ℂ) x = conj (g (-x)) := by
    change m x • 𝓕 (fun y => conj (f y)) x = _
    rw [fourier_conjugate,Real.fourierInv_eq_fourier_neg]
    simp [g,m,Complex.real_smul]
  simp only [besselTest,SchwartzMap.fourierMultiplierCLM_apply,SchwartzMap.fourierInv_coe,
    SchwartzMap.smulLeftCLM_apply hm,SchwartzMap.fourier_coe]
  change 𝓕⁻ (fun x => m x • 𝓕 (testConj f : Plane → ℂ) x) p = conj (𝓕⁻ g p)
  rw [Real.fourierInv_eq_fourier_comp_neg,← fourier_conjugate]
  simp only [h,neg_neg]

private def coeffConj : Coeff →L[ℝ] Coeff :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

private theorem coeffConj_apply (hs : 1 < s) (a : Coeff) (p : Plane) :
    sobolevEmbed hs (coeffConj a) p = conj (sobolevEmbed hs a p) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.induction_on (p := fun b => sobolevEmbed hs (coeffConj b) p =
    conj (sobolevEmbed hs b p)) a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  have he : coeffConj (f.toLp 2 volume) = (testConj f).toLp 2 volume := by
    apply Lp.ext
    apply (Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL _).trans
    apply Filter.EventuallyEq.trans _ ((testConj f).coeFn_toLp two_ne_zero volume).symm
    filter_upwards [f.coeFn_toLp two_ne_zero volume] with x hx
    rw [hx]
    rfl
  rw [SchwartzMap.toLpCLM_apply,he,test_embed,test_embed,bessel_conjugate]

/-- Projection onto Sobolev coordinates whose representatives are real. -/
def turnRealCoeff : Coeff →L[ℝ] Coeff :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ Coeff + coeffConj)

theorem turnRealCoeff_apply (hs : 1 < s) (a : Coeff) (p : Plane) :
    sobolevEmbed hs (turnRealCoeff a) p = ((sobolevEmbed hs a p).re : ℂ) := by
  change sobolevEmbed hs ((1/2 : ℝ) • (a + coeffConj a)) p = _
  rw [map_smul,map_add]
  change (1/2 : ℝ) • (sobolevEmbed hs a p + sobolevEmbed hs (coeffConj a) p) = _
  rw [coeffConj_apply,Complex.add_conj,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  ring

/-- Read the real component in physical plane coordinates. -/
def turnScalar (hs : 1 < s) (a : Coeff) (p : XY) : ℝ :=
  (sobolevEmbed hs a (Finite.xy.symm p)).re

def turnCore (hs : 1 < s) : Submodule ℝ Coeff where
  carrier := {a | ContDiff ℝ ∞ (turnScalar hs a)}
  zero_mem' := by
    change ContDiff ℝ ∞ (turnScalar hs 0)
    rw [show turnScalar hs 0 = fun _ => 0 by funext p; simp [turnScalar]]
    exact contDiff_const
  add_mem' := by
    intro a b ha hb
    have he : turnScalar hs (a+b) = turnScalar hs a + turnScalar hs b := by
      funext p
      simp [turnScalar]
    change ContDiff ℝ ∞ (turnScalar hs (a+b))
    rw [he]
    exact ContDiff.add ha hb
  smul_mem' := by
    intro c a ha
    have he : turnScalar hs (c • a) = fun p => c * turnScalar hs a p := by
      funext p
      simp [turnScalar,Complex.real_smul]
    change ContDiff ℝ ∞ (turnScalar hs (c • a))
    rw [he]
    exact contDiff_const.mul ha


theorem turnCore_dense (hs : 1 < s) : Dense (turnCore hs : Set Coeff) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  apply Dense.mono _ hd
  rintro _ ⟨f,rfl⟩
  change ContDiff ℝ ∞ (turnScalar hs (f.toLp 2 volume))
  have he : turnScalar hs (f.toLp 2 volume) =
      Complex.reCLM ∘ besselTest s f ∘ Finite.xy.symm := by
    funext p
    rw [turnScalar,test_embed]
    rfl
  rw [he]
  exact Complex.reCLM.contDiff.comp (((besselTest s f).smooth ⊤).comp Finite.xy.symm.contDiff)

/-- Apply a fixed cutoff and project onto real fields in one bounded map. -/
theorem turn_cut_mul (hs : 1 < s) {χ : XY → ℝ} (hd : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∃ T : Coeff →L[ℝ] Coeff, ∀ a, PlaneRep s (T a) (χ * turnScalar hs a) := by
  obtain ⟨c,hc'⟩ := smooth_coord hs (Complex.ofRealCLM.contDiff.comp
    (hd.comp Finite.xy.contDiff)) ((hc.comp_homeomorph Finite.xy.toHomeomorph).comp_left rfl)
  let T := (strongMul hs c).comp turnRealCoeff
  refine ⟨T,fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := sobolevEmbed_represents hs (T a)
  refine ⟨b,hb.trans (zero_rep b).symm,he.trans ?_⟩
  filter_upwards with p
  simp only [T,ContinuousLinearMap.comp_apply,strongMul_apply,hc',turnRealCoeff_apply,
    Pi.mul_apply,turnScalar,Finite.xy.symm_apply_apply,Complex.ofReal_mul]
  rfl

end Dust.Spectral
