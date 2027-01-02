import Ring.SpatialEmbed

noncomputable section
open LineDeriv FourierTransform TemperedDistribution MeasureTheory
open scoped SchwartzMap ContDiff InnerProductSpace
namespace Dust.Spectral.Spatial

set_option maxHeartbeats 1200000

private def derivSymbol (v p : Domain) : ℂ :=
  ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) : ℂ) * Complex.I

private theorem deriv_local (v : Domain) (a : FreqL1) :
    LocallyIntegrable (fun p => derivSymbol v p * a p) volume :=
  ((Lp.memLp a).locallyIntegrable le_rfl).continuous_mul (by unfold derivSymbol; fun_prop)

private theorem deriv_eval {a : FreqL1} {f : Field} (h : 𝓕 f = (a : Field)) (v : Domain)
    (φ : 𝓢(Domain, ℂ)) :
    𝓕 (∂_{v} f) φ = ∫ p, φ p * (derivSymbol v p * a p) := by
  rw [fourier_lineDerivOp_eq, h]
  have ht : (fun p : Domain => (⟪p, v⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  simp [smulLeftCLM_apply_apply, ht]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp [derivSymbol, real_inner_comm v p]
  ring

private theorem deriv_test_integrable (a : FreqL1) (v : Domain) (φ : 𝓢(Domain, ℂ)) :
    Integrable (fun p => φ p * (derivSymbol v p * a p)) volume := by
  let ψ := SchwartzMap.smulLeftCLM ℂ (derivSymbol v) φ
  have ht : (derivSymbol v).HasTemperateGrowth := by unfold derivSymbol; fun_prop
  have hb := (memLp_one_iff_integrable.mp (Lp.memLp a)).bdd_mul
    ψ.continuous.aestronglyMeasurable (.of_forall (SchwartzMap.norm_le_seminorm ℝ ψ))
  apply hb.congr
  filter_upwards with p
  simp [ψ, ht, mul_assoc, mul_left_comm]

private theorem freq_iff {T : Field} {g : FreqL1} {r : Domain → ℂ}
    (hr : LocallyIntegrable r volume)
    (he : ∀ φ : 𝓢(Domain, ℂ), T φ = ∫ p, φ p * r p) :
    T = (g : Field) ↔ ∀ᵐ p ∂volume, g p = r p := by
  constructor
  · intro h
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable le_rfl) hr
    intro u hu huc
    have hu₁ : HasCompactSupport (Complex.ofRealCLM ∘ u) := huc.comp_left rfl
    have hu₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
    have ht := he (hu₁.toSchwartzMap hu₂)
    rw [h, Lp.toTemperedDistribution_apply] at ht
    simpa [Complex.real_smul] using ht
  · intro h
    ext1 φ
    rw [he, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [h] with p hp
    rw [hp, smul_eq_mul]

theorem deriv_freq {a : FreqL1} {f : Field} (h : 𝓕 f = (a : Field)) (v : Domain)
    {g : FreqL1} (hg : 𝓕 (∂_{v} f) = (g : Field)) :
    ∀ᵐ p ∂volume, g p = ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) : ℂ) * Complex.I * a p :=
  (freq_iff (deriv_local v a) (deriv_eval h v)).mp hg

theorem deriv_freq_triple {a b c : FreqL1} {f j k : Field} (ha : 𝓕 f = (a : Field))
    (hb : 𝓕 j = (b : Field)) (hc : 𝓕 k = (c : Field)) (v w z : Domain) {g : FreqL1} :
    𝓕 (∂_{v} f + ∂_{w} j + ∂_{z} k) = (g : Field) ↔ ∀ᵐ p ∂volume,
      g p = ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) : ℂ) * Complex.I * a p +
        ((2 * Real.pi * ⟪w, p⟫_ℝ : ℝ) : ℂ) * Complex.I * b p +
        ((2 * Real.pi * ⟪z, p⟫_ℝ : ℝ) : ℂ) * Complex.I * c p := by
  apply freq_iff (((deriv_local v a).add (deriv_local w b)).add (deriv_local z c))
  intro φ
  simp only [Pi.add_apply, mul_add]
  have ia := deriv_test_integrable a v φ
  have ib := deriv_test_integrable b w φ
  have iab : Integrable (fun p => φ p * (derivSymbol v p * a p) +
      φ p * (derivSymbol w p * b p)) volume := ia.add ib
  rw [integral_add iab (deriv_test_integrable c z φ), integral_add ia ib]
  simp [deriv_eval ha v, deriv_eval hb w, deriv_eval hc z]

end Dust.Spectral.Spatial
