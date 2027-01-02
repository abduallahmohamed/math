import Ring.JetRestrict

noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Dust.Spectral

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}

private lemma slice_deriv {e : ℝ} {z : E} (h : DifferentiableAt ℝ f (e,z)) :
    HasFDerivAt (fun y => f (e,y))
      ((fderiv ℝ f (e,z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z := by
  have hi : HasFDerivAt (fun w : E => (e,w)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact h.hasFDerivAt.comp z hi

/-- One Lipschitz constant controls the whole family on a fixed neighborhood. -/
private lemma slice_bound (hf : ContDiffAt ℝ ∞ f (0,0)) :
    ∃ s ∈ 𝓝 (0:E), ∃ C : ℝ, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ y ∈ s,
      DifferentiableAt ℝ (fun z => f (e,z)) y ∧ DifferentiableAt ℝ (fun z => f (0,z)) y ∧
      ‖firstJet (fun z => f (e,z)) y - firstJet (fun z => f (0,z)) y‖ ≤ C * ‖e‖ := by
  have h1 : ContDiffAt ℝ 1 f (0,0) := hf.of_le (by simp)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ f) (0,0) := hf.fderiv_right (by simp)
  have hp : ContDiffAt ℝ 1
      (fun p => (f p, (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ E))) (0,0) :=
    h1.prodMk (h2.clm_comp contDiffAt_const)
  obtain ⟨K,t,ht,hK⟩ := hp.exists_lipschitzOnWith
  have hd : ∀ᶠ p in 𝓝 ((0:ℝ),(0:E)), DifferentiableAt ℝ f p :=
    (h1.eventually (by simp)).mono (fun _ hz => hz.differentiableAt one_ne_zero)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (inter_mem ht hd)
  refine ⟨V,hV,K,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with e he
  intro y hy
  have a := hUV (show (e,y) ∈ U ×ˢ V from ⟨he,hy⟩)
  have b := hUV (show ((0:ℝ),y) ∈ U ×ˢ V from ⟨mem_of_mem_nhds hU,hy⟩)
  refine ⟨(slice_deriv a.2).differentiableAt,(slice_deriv b.2).differentiableAt,?_⟩
  have hk := hK.dist_le_mul _ a.1 _ b.1
  have hdist : dist (e,y) ((0:ℝ),y) = ‖e‖ := by simp [Prod.dist_eq]
  rw [hdist,dist_eq_norm] at hk
  unfold firstJet
  rw [(slice_deriv a.2).fderiv,(slice_deriv b.2).fderiv]
  exact hk

lemma slice_diff (hf : ContDiffAt ℝ ∞ f (0,0)) :
    ∃ s ∈ 𝓝 (0:E), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ _he : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ s,
      DifferentiableAt ℝ (fun z => f (e,z)) y ∧ DifferentiableAt ℝ (fun z => f (0,z)) y := by
  obtain ⟨s,hs,_,h⟩ := slice_bound hf
  refine ⟨s,hs,?_⟩
  filter_upwards [h] with e he
  exact fun _ y hy => ⟨(he y hy).1,(he y hy).2.1⟩

theorem jet_slice (hf : ContDiffAt ℝ ∞ f (0,0)) :
    RestrictedJetLimit (fun e z => f (e.val,z)) (fun z => f (0,z)) 0 := by
  obtain ⟨s,hs,C,h⟩ := slice_bound hf
  refine ⟨s,hs,?_⟩
  intro δ hδ
  have ht : ∀ᶠ e in 𝓝 (0:ℝ), C * ‖e‖ < δ :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hδ)
  filter_upwards [h,ht.filter_mono nhdsWithin_le_nhds] with e he hk
  intro _ y hy
  have hlt := ((he y hy).2.2).trans_lt hk
  rw [Prod.norm_def] at hlt
  exact max_lt_iff.mp hlt

end Dust.Spectral
