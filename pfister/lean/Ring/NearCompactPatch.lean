import Ring.PatchNewton
import Ring.NearWeighted
import Ring.NearCompactNewton

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s : ℝ}

private theorem patch_lower_value {t : ℝ} (ht : 3/2 < t) (h : t ≤ s)
    (a : Coeff) (p : Domain) :
    sobolevEmbed ht (lower h a) p = sobolevEmbed (ht.trans_le h) a p := by
  obtain ⟨f,hf,he⟩ := sobolevEmbed_represents (ht.trans_le h) a
  have ha := sobolevEmbed_ae ht _ f ((lower_spec h a).trans hf)
  exact congrFun (Measure.eq_of_ae_eq (ha.symm.trans he)
    (sobolevEmbed ht _).continuous (sobolevEmbed _ a).continuous) p

private theorem patch_lower_shells {t : ℝ} (h : t ≤ s) :
    ∃ T : Shells →L[ℝ] Shells, ∀ a j, T a j = lower h (a j) :=
  bounded_rows (fun j => (lower h).comp (BoundedContinuousFunction.evalCLM ℝ j))
    ‖lower h‖ (norm_nonneg (lower h)) (fun a j =>
      ((lower h).le_opNorm (a j)).trans
        (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm j) (norm_nonneg (lower h))))

/-- Use the pulled potential on the ball and the physical potential on shells
where the change of coordinates is the identity. -/
theorem near_patch_newton (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ A : Motion hs × weightedSource hs r → Pieces,
      (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ A z) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
      ∀ b : weightedSource hs r, Patch hs 1 r (A (u,b)) (pulledNewton hs u b.val.1) := by
  obtain ⟨χ,hχ,_⟩ := ball_cut (show 0 < 2*r by linarith)
  obtain ⟨B,hb,hB⟩ := near_compact_newton hs χ
  obtain ⟨C,hc,hC⟩ := near_weighted_newton hs hr
  have h₁ : s-1 ≤ s := by linarith
  have h₂ : s-1 ≤ s-1+2 := by linarith
  obtain ⟨T,hT⟩ := patch_lower_shells h₂
  let K : (Motion hs × weightedSource hs r) →L[ℝ] (Motion hs × sourceSpace hs) :=
    (ContinuousLinearMap.id ℝ (Motion hs)).prodMap
      ((ContinuousLinearMap.fst ℝ _ _).comp (weightedSource hs r).subtypeL)
  refine ⟨fun z => (lower h₁ (B (K z)), T (C z)),?_,?_⟩
  · intro b
    have hk : Tendsto K (𝓝 (0,b)) (𝓝 (0,b.val.1)) := K.continuous.continuousAt
    filter_upwards [hk.eventually (hb b.val.1),hc b] with z hm hz
    have hd : ContDiffAt ℝ ∞ K z := by unfold K; fun_prop
    exact ((lower h₁).contDiff.contDiffAt.comp _ (hm.comp (f := K) z hd)).prodMk
      (T.contDiff.contDiffAt.comp _ hz)
  filter_upwards [hB,hC] with u hu hv
  intro hfix b
  constructor
  · intro p hp
    change sobolevEmbed hs (lower h₁ (B (u,b.val.1))) p = _
    rw [patch_lower_value hs h₁,hu,hχ _ hp,one_mul]
  intro j p hl hh
  change sobolevEmbed hs (T (C (u,b)) j) p = _
  have he := fixed_outside hs hr u hfix j p.ofLp ⟨by linarith,by linarith⟩
  rw [hT,patch_lower_value hs h₂,(hv hfix b j p hl hh).1]
  simp only [rescale,pulledNewton,Function.comp_apply,he]
  rfl

end Dust.Spectral.Spatial
