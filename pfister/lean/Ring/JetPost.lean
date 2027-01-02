import Ring.JetRestrict

open Set Filter Topology
namespace Dust.Spectral

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Postcomposing with a fixed bounded linear map preserves local uniform
convergence of both values and derivatives. -/
theorem RestrictedJetLimit.post {f : ThinIndex → E → F} {g : E → F} {u : E}
    (h : RestrictedJetLimit f g u) (L : F →L[ℝ] G)
    (hd : ∃ s ∈ 𝓝 u, ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ s,
      DifferentiableAt ℝ (f ⟨e,he⟩) y ∧ DifferentiableAt ℝ g y) :
    RestrictedJetLimit (fun e => L ∘ f e) (L ∘ g) u := by
  obtain ⟨s,hs,hlim⟩ := h
  obtain ⟨t,ht,hdiff⟩ := hd
  refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
  intro δ hδ
  filter_upwards [hlim (δ / (‖L‖+1)) (by positivity), hdiff] with e he hd'
  intro hi y hy
  obtain ⟨hv,hj⟩ := he hi y hy.1
  obtain ⟨hf,hg⟩ := hd' hi y hy.2
  constructor
  · simp only [Function.comp_apply,← map_sub]
    exact scaled_error (norm_nonneg L) (norm_nonneg _) (L.le_opNorm _) hv
  have deriv {k : E → F} (hk : DifferentiableAt ℝ k y) :
      fderiv ℝ (L ∘ k) y = L.comp (fderiv ℝ k y) :=
    (L.hasFDerivAt.comp y hk.hasFDerivAt).fderiv
  rw [deriv hf,deriv hg,← ContinuousLinearMap.comp_sub]
  exact scaled_error (norm_nonneg L) (norm_nonneg _) (L.opNorm_comp_le _) hj

end Dust.Spectral
