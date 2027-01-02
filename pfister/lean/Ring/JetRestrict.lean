import Ring.DiskLimit

noncomputable section
open Set Filter Topology
namespace Dust.Spectral

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def RestrictedJetLimit (f : ThinIndex → E → F) (g : E → F) (x : E) :=
  ∃ s ∈ 𝓝 x, ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[>] (0:ℝ),
    ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ s,
    ‖f ⟨e,he⟩ y - g y‖ < δ ∧ ‖fderiv ℝ (f ⟨e,he⟩) y - fderiv ℝ g y‖ < δ

/-- Local uniform convergence of values and derivatives passes through
fixed bounded linear maps on both sides. -/
theorem jet_restrict {f : ThinIndex → ForceParam → Pair} {g : ForceParam → Pair} {x : E}
    (T : E →L[ℝ] ForceParam) (L : Pair →L[ℝ] F) (h : LocalJetLimit f g (T x))
    (hd : ∃ s ∈ 𝓝 (T x), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ s,
      DifferentiableAt ℝ (f ⟨e,he⟩) y ∧ DifferentiableAt ℝ g y) :
    RestrictedJetLimit (fun e => L ∘ f e ∘ T) (L ∘ g ∘ T) x := by
  obtain ⟨s,hs,hlim⟩ := h
  obtain ⟨t,ht,hdiff⟩ := hd
  refine ⟨T ⁻¹' (s ∩ t),T.continuous.continuousAt.preimage_mem_nhds (inter_mem hs ht),?_⟩
  intro δ hδ
  let ε := δ / (‖L‖+1)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [hlim (min ε (ε / (‖T‖+1))) (by positivity),hdiff] with e he hd'
  intro hi y hy
  obtain ⟨hv,hj⟩ := he hi (T y) hy.1
  obtain ⟨hf,hg⟩ := hd' hi (T y) hy.2
  constructor
  · simp only [Function.comp_apply,← map_sub]
    exact scaled_error (norm_nonneg L) (norm_nonneg _) (L.le_opNorm _) (lt_min_iff.mp hv).1
  have deriv {k : ForceParam → Pair} (hk : DifferentiableAt ℝ k (T y)) :
      fderiv ℝ (L ∘ k ∘ T) y = L.comp ((fderiv ℝ k (T y)).comp T) :=
    (L.hasFDerivAt.comp y (hk.hasFDerivAt.comp y T.hasFDerivAt)).fderiv
  rw [deriv hf,deriv hg,← ContinuousLinearMap.comp_sub,← ContinuousLinearMap.sub_comp]
  refine scaled_error (norm_nonneg L) (norm_nonneg _) (L.opNorm_comp_le _) ?_
  apply scaled_error (norm_nonneg T) (norm_nonneg _) _ (lt_min_iff.mp hj).2
  rw [mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end Dust.Spectral
#print axioms Dust.Spectral.jet_restrict
