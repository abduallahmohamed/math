import Ring.SpatialLaw
import Mathlib.Analysis.Fourier.FourierTransformDeriv

noncomputable section
open MeasureTheory FourierTransform Filter
open scoped InnerProductSpace
namespace Dust.Spectral.Spatial
attribute [local instance 101] secondCountableTopologyEither_of_left

private def wave (y p : Domain) : ℂ := Real.fourierChar ⟪p, y⟫_ℝ

private theorem wave_norm (y p : Domain) : ‖wave y p‖ = 1 := by
  simp [wave]

private theorem wave_int (y : Domain) {a : Domain → ℂ} (ha : Integrable a) :
    Integrable (fun p => wave y p * a p) := by
  have hw : Continuous (wave y) := by
    exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).subtypeVal
  exact ha.bdd_mul hw.aestronglyMeasurable (.of_forall fun p => (wave_norm y p).le)

private theorem wave_deriv (x v p : Domain) (t : ℝ) :
    HasDerivAt (fun r : ℝ => wave (x + r • v) p)
      (wave (x + t • v) p * freqSymbol v p) t := by
  have hi : HasDerivAt (fun r : ℝ => ⟪p, x + r • v⟫_ℝ) ⟪v, p⟫_ℝ t := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm v p]
    simpa using ((hasDerivAt_id' t).mul_const ⟪v, p⟫_ℝ).const_add ⟪p, x⟫_ℝ
  have hval : wave (x + t • v) p * freqSymbol v p =
      ⟪v, p⟫_ℝ • (2 * Real.pi * Complex.I * wave (x + t • v) p) := by
    simp [freqSymbol, Complex.real_smul]
    ring
  rw [hval]
  exact (Real.hasDerivAt_fourierChar _).scomp t hi

set_option maxHeartbeats 1000000 in
/-- Differentiation under Fourier inversion needs only the moment in direction v. -/
theorem fourierInv_hasDerivAt {a g : Domain → ℂ} {v : Domain} (ha : Integrable a)
    (hg : Integrable g) (h : ∀ᵐ p ∂volume, g p = freqSymbol v p * a p) (x : Domain) :
    HasDerivAt (fun t : ℝ => 𝓕⁻ a (x + t • v)) (𝓕⁻ g x) 0 := by
  let F (t : ℝ) (p : Domain) := wave (x + t • v) p * a p
  let G (t : ℝ) (p : Domain) := wave (x + t • v) p * g p
  have hd : ∀ᵐ p ∂volume, ∀ t ∈ Set.univ, HasDerivAt (F · p) (G t p) t := by
    filter_upwards [h] with p hp
    intro t _
    simpa only [F, G, hp, mul_assoc] using (wave_deriv x v p t).mul_const (a p)
  have hb : ∀ᵐ p ∂volume, ∀ t ∈ Set.univ, ‖G t p‖ ≤ ‖g p‖ := by
    exact .of_forall fun p t _ => by simp [G, wave_norm]
  have hm : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    .of_forall fun t => (wave_int (x + t • v) ha).aestronglyMeasurable
  have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun p => ‖g p‖) Filter.univ_mem hm
    (wave_int (x + (0 : ℝ) • v) ha) (wave_int (x + (0 : ℝ) • v) hg).aestronglyMeasurable hb hg.norm hd).2
  simpa only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, F, G, wave, zero_smul,
    add_zero] using hi

variable {s : ℝ}

lemma embed_frequency (hs : 3/2 < s) (x : Coeff) :
    (sobolevEmbed hs x : Domain → ℂ) = 𝓕⁻ (specL hs x : Domain → ℂ) := by
  change (Real.Lp.fourierTransformInvCLM Domain ℂ (specL hs x) : Domain → ℂ) = _
  rw [Real.Lp.fourierTransformInvCLM_apply,Real.Lp.coe_fourierTransformInv]

theorem embed_derivative (hs : 3/2 < s-1) (x : Coeff) (i : Fin 3) (p : Domain) :
    HasDerivAt (fun t : ℝ => sobolevEmbed (show 3/2 < s by linarith) x (p + t • axes i))
      (sobolevEmbed hs (diff s i x) p) 0 := by
  have h : 3/2 < s := by linarith
  simp only [embed_frequency]
  apply fourierInv_hasDerivAt (l1_int _) (l1_int _)
  apply deriv_freq (specL_eq h x)
  change 𝓕 (D i (represent s x)) = _
  rw [← diff_spec]
  exact specL_eq hs (diff s i x)

end Dust.Spectral.Spatial
