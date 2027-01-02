import Ring.TraceCylinder

noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ComplexConjugate ContDiff
namespace Dust.Spectral.Spatial
variable {s : ℝ}

private def besselTest (s : ℝ) (f : 𝓢(Domain, ℂ)) : 𝓢(Domain, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun x : Domain => ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)) f

private theorem test_embed (hs : 3/2 < s) (f : 𝓢(Domain, ℂ)) (p : Domain) :
    sobolevEmbed hs (f.toLp 2 volume) p = besselTest s f p := by
  let g := besselTest s f
  have h : represent s (f.toLp 2 volume) = ((g.toLp 2 volume : Coeff) : Field) := by
    change besselPotential Domain ℂ (-s) ((f.toLp 2 volume : Coeff) : Field) = _
    rw [besselPotential,Lp.toTemperedDistribution_toLp_eq,Lp.toTemperedDistribution_toLp_eq,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop)]
    congr 1
    exact SchwartzMap.fourierMultiplierCLM_ofReal ℂ
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow Domain (-s/2)) f
  have ha : (sobolevEmbed hs (f.toLp 2 volume) : Domain → ℂ) =ᵐ[volume] g :=
    (sobolevEmbed_ae hs _ _ h).symm.trans (g.coeFn_toLp two_ne_zero volume)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed hs _).continuous
    g.continuous).mp ha) p

theorem trace_dense (hs : 3/2 < s) :
    Dense {a : Coeff | ∃ f : Space → ℂ, ContDiff ℝ ∞ f ∧
      ∀ p : Domain, sobolevEmbed hs a p = f p.ofLp} := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Domain)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  apply Dense.mono _ hd
  rintro _ ⟨g,rfl⟩
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  exact ⟨besselTest s g ∘ L,((besselTest s g).smooth ⊤).comp L.contDiff,test_embed hs g⟩

private theorem fourier_conjugate (f : Domain → ℂ) (p : Domain) :
    𝓕 (fun x => conj (f x)) p = conj (𝓕⁻ f p) := by
  rw [Real.fourier_eq',Real.fourierInv_eq',← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [smul_eq_mul,← Complex.exp_conj,map_ofNat]

private def testConj (f : 𝓢(Domain, ℂ)) : 𝓢(Domain, ℂ) :=
  f.postcompCLM Complex.conjCLE.toContinuousLinearMap

private theorem bessel_conjugate (s : ℝ) (f : 𝓢(Domain, ℂ)) (p : Domain) :
    besselTest s (testConj f) p = conj (besselTest s f p) := by
  let m := fun x : Domain => ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)
  have hm := Function.hasTemperateGrowth_one_add_norm_sq_rpow Domain (-s/2)
  let g := fun x => m x • 𝓕 (f : Domain → ℂ) x
  have h (x : Domain) :
      m x • 𝓕 (testConj f : Domain → ℂ) x = conj (g (-x)) := by
    change m x • 𝓕 (fun y => conj (f y)) x = _
    rw [fourier_conjugate,Real.fourierInv_eq_fourier_neg]
    simp [g,m,Complex.real_smul]
  simp only [besselTest,SchwartzMap.fourierMultiplierCLM_apply,SchwartzMap.fourierInv_coe,
    SchwartzMap.smulLeftCLM_apply hm,SchwartzMap.fourier_coe]
  change 𝓕⁻ (fun x => m x • 𝓕 (testConj f : Domain → ℂ) x) p = conj (𝓕⁻ g p)
  rw [Real.fourierInv_eq_fourier_comp_neg,← fourier_conjugate]
  simp only [h,neg_neg]

private def coeffConj : Coeff →L[ℝ] Coeff :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

private theorem coeffConj_apply (hs : 3/2 < s) (a : Coeff) (p : Domain) :
    sobolevEmbed hs (coeffConj a) p = conj (sobolevEmbed hs a p) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Domain)) :=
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
def realCoeff : Coeff →L[ℝ] Coeff :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ Coeff + coeffConj)

theorem realCoeff_apply (hs : 3/2 < s) (a : Coeff) (p : Domain) :
    sobolevEmbed hs (realCoeff a) p = ((sobolevEmbed hs a p).re : ℂ) := by
  change sobolevEmbed hs ((1/2 : ℝ) • (a + coeffConj a)) p = _
  rw [map_smul,map_add]
  change (1/2 : ℝ) • (sobolevEmbed hs a p + sobolevEmbed hs (coeffConj a) p) = _
  rw [coeffConj_apply,Complex.add_conj,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  ring

theorem realCoeff_fixed (hs : 3/2 < s) {a : Coeff}
    (ha : ∀ p, (sobolevEmbed hs a p).im = 0) : realCoeff a = a := by
  apply sobolevEmbed_injective hs
  apply BoundedContinuousFunction.ext
  intro p
  rw [realCoeff_apply]
  exact Complex.ext rfl (ha p).symm

theorem trace_real_dense (hs : 3/2 < s) {a : Coeff}
    (ha : ∀ p, (sobolevEmbed hs a p).im = 0) :
    a ∈ closure {b : Coeff | ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧
      ∀ p : Domain, sobolevEmbed hs b p = (f p.ofLp : ℂ)} := by
  have hm : Set.MapsTo realCoeff
      {b : Coeff | ∃ f : Space → ℂ, ContDiff ℝ ∞ f ∧
        ∀ p : Domain, sobolevEmbed hs b p = f p.ofLp}
      {b : Coeff | ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧
        ∀ p : Domain, sobolevEmbed hs b p = (f p.ofLp : ℂ)} := by
    rintro b ⟨f,hf,he⟩
    exact ⟨Complex.reCLM ∘ f,Complex.reCLM.contDiff.comp hf,fun p => by
      rw [realCoeff_apply,he]; rfl⟩
  rw [← realCoeff_fixed hs ha]
  exact hm.closure realCoeff.continuous (trace_dense hs a)

end Dust.Spectral.Spatial
