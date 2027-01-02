import Ring.JetRestrict

noncomputable section
open Set Filter Topology
namespace Dust.Spectral

variable {E F Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f f' : ThinIndex → E → F} {g g' : E → F} {u : E}

/-- Transfer uniform first-order convergence to affine coordinates centered at u. -/
theorem RestrictedJetLimit.affine (h : RestrictedJetLimit f g u) (L : Z →L[ℝ] E)
    (hd : ∃ s ∈ 𝓝 u, ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ s,
      DifferentiableAt ℝ (f ⟨e,he⟩) y ∧ DifferentiableAt ℝ g y) :
    RestrictedJetLimit (fun e z => f e (u + L z)) (fun z => g (u + L z)) 0 := by
  obtain ⟨s,hs,hlim⟩ := h
  obtain ⟨t,ht,hdiff⟩ := hd
  let T : Z → E := fun z => u + L z
  have hc : ContinuousAt T 0 := (continuous_const.add L.continuous).continuousAt
  have hst : s ∩ t ∈ 𝓝 (T 0) := by simpa [T] using inter_mem hs ht
  refine ⟨T ⁻¹' (s ∩ t),hc.preimage_mem_nhds hst,?_⟩
  intro δ hδ
  filter_upwards [hlim (min δ (δ / (‖L‖+1))) (by positivity),hdiff] with e he hd'
  intro hi z hz
  obtain ⟨hv,hj⟩ := he hi (T z) hz.1
  obtain ⟨hf,hg⟩ := hd' hi (T z) hz.2
  refine ⟨(lt_min_iff.mp hv).1,?_⟩
  have hT : HasFDerivAt T L z := L.hasFDerivAt.const_add u
  have deriv {k : E → F} (hk : DifferentiableAt ℝ k (T z)) :
      fderiv ℝ (fun w => k (u + L w)) z = (fderiv ℝ k (T z)).comp L :=
    (hk.hasFDerivAt.comp z hT).fderiv
  rw [deriv hf,deriv hg,← ContinuousLinearMap.sub_comp]
  apply scaled_error (norm_nonneg L) (norm_nonneg _) _ (lt_min_iff.mp hj).2
  rw [mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Add two converging terms on the intersection of their fixed neighborhoods. -/
theorem RestrictedJetLimit.add (h : RestrictedJetLimit f g u) (h' : RestrictedJetLimit f' g' u)
    (hd : ∃ s ∈ 𝓝 u, ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ s,
      DifferentiableAt ℝ (f ⟨e,he⟩) y ∧ DifferentiableAt ℝ g y ∧
      DifferentiableAt ℝ (f' ⟨e,he⟩) y ∧ DifferentiableAt ℝ g' y) :
    RestrictedJetLimit (fun e y => f e y + f' e y) (fun y => g y + g' y) u := by
  obtain ⟨s,hs,hlim⟩ := h
  obtain ⟨t,ht,hlim'⟩ := h'
  obtain ⟨v,hv,hdiff⟩ := hd
  refine ⟨s ∩ t ∩ v,inter_mem (inter_mem hs ht) hv,?_⟩
  intro δ hδ
  filter_upwards [hlim (δ/2) (half_pos hδ),hlim' (δ/2) (half_pos hδ),hdiff] with e he he' hd'
  intro hi y hy
  obtain ⟨ha,hb⟩ := he hi y hy.1.1
  obtain ⟨hc,hk⟩ := he' hi y hy.1.2
  obtain ⟨hf,hg,hf',hg'⟩ := hd' hi y hy.2
  constructor
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add ha hc).trans_eq (add_halves δ))
  change ‖fderiv ℝ (f ⟨e,hi⟩ + f' ⟨e,hi⟩) y - fderiv ℝ (g + g') y‖ < δ
  rw [(hf.hasFDerivAt.add hf'.hasFDerivAt).fderiv,
    (hg.hasFDerivAt.add hg'.hasFDerivAt).fderiv,add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hb hk).trans_eq (add_halves δ))

end Dust.Spectral
