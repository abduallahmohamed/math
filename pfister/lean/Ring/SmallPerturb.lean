import Ring.SmallSlice

noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem small_perturb {F G : P × E → E} (hf : ContDiffAt ℝ 1 F (0,0))
    (hg : ContDiffAt ℝ 1 G (0,0)) (hz : ∀ᶠ u in 𝓝 (0:E), G (0,u) = 0)
    (hsmall : ‖fderiv ℝ (fun u => F (0,u)) 0‖ < 1) :
    ∀ᶠ p in 𝓝 (0:P), ‖fderiv ℝ (fun u => F (p,u) + G (p,u)) 0‖ < 1 := by
  let A := fun p : P => (fderiv ℝ (F + G) (p,0)).comp (ContinuousLinearMap.inr ℝ P E)
  have hd : ContDiffAt ℝ 1 (F + G) (0,0) := hf.add hg
  have hc : ContinuousAt A 0 :=
    ((hd.continuousAt_fderiv one_ne_zero).comp
      (f:=fun p : P => (p,(0:E))) (continuousAt_id.prodMk_nhds continuousAt_const)).clm_comp
        continuousAt_const
  have he : ∀ᶠ p in 𝓝 (0:P), fderiv ℝ (fun u => F (p,u) + G (p,u)) 0 = A p := by
    have ht : Tendsto (fun p : P => (p,(0:E))) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (hd.eventually (by norm_num))] with p hp
    exact ((hp.differentiableAt one_ne_zero).hasFDerivAt.comp (0:E)
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) p (0:E))).fderiv
  have hbase : (fun u => F (0,u) + G (0,u)) =ᶠ[𝓝 (0:E)] fun u => F (0,u) := by
    filter_upwards [hz] with u hu
    rw [hu,add_zero]
  have h0 : ‖A 0‖ < 1 := by
    rw [← he.self_of_nhds,hbase.fderiv_eq (𝕜:=ℝ)]
    exact hsmall
  filter_upwards [he,hc.norm.eventually (gt_mem_nhds h0)] with p hp h
  rwa [hp]

end Dust.Spectral.Spatial
