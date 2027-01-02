import Ring.ShiftEquation
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem small_slice {F : P × E → E} (hd : ContDiffAt ℝ 1 F (0,0))
    (hz : ∀ᶠ x in 𝓝 (0:E), F (0,x) = 0) :
    ∀ᶠ p in 𝓝 (0:P), ‖fderiv ℝ (fun x => F (p,x)) 0‖ < 1 := by
  let A := fun p : P => (fderiv ℝ F (p,0)).comp (ContinuousLinearMap.inr ℝ P E)
  have hc : ContinuousAt A 0 :=
    ((hd.continuousAt_fderiv one_ne_zero).comp
      (f:=fun p : P => (p,(0:E))) (continuousAt_id.prodMk_nhds continuousAt_const)).clm_comp
        continuousAt_const
  have he : ∀ᶠ p in 𝓝 (0:P), fderiv ℝ (fun x => F (p,x)) 0 = A p := by
    have ht : Tendsto (fun p : P => (p,(0:E))) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (hd.eventually (by norm_num))] with p hp
    exact ((hp.differentiableAt one_ne_zero).hasFDerivAt.comp (0:E)
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) p (0:E))).fderiv
  have h0 : A 0 = 0 := by
    rw [← he.self_of_nhds]
    exact ((hasFDerivAt_const (𝕜:=ℝ) (0:E) (0:E)).congr_of_eventuallyEq hz).fderiv
  filter_upwards [he,hc.norm.eventually (gt_mem_nhds (show ‖A 0‖ < 1 by simp [h0]))]
    with p hp h
  rwa [hp]

end Dust.Spectral.Spatial
