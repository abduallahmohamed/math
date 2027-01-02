import Ring.ExtendedBranch

noncomputable section
open Filter Topology Metric
namespace Dust.Spectral

/-- Injectivity upgrades an estimate modulo a compact operator to a uniform
lower bound. Only the domain needs to be complete. -/
theorem div_closed {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : E →L[ℝ] G) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (L : E →L[ℝ] F) (Q : F →L[ℝ] G) (K : E →L[ℝ] G)
    (hk : IsCompactOperator K) (he : ∀ x, i x = K x + Q (L x))
    (hl : Function.Injective L) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖L x‖ := by
  by_contra! h
  have bad (n : ℕ) : ∃ x : E, ‖x‖ = 1 ∧ ‖L x‖ ≤ 1 / ((n:ℝ)+1) := by
    obtain ⟨x,hx⟩ := h (n+1) (by positivity)
    have hp : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
    refine ⟨‖x‖⁻¹ • x,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      apply le_of_lt
      rwa [inv_mul_lt_iff₀ hp,mul_one_div,lt_div_iff₀ (by positivity),mul_comm]
  choose x hx hb using bad
  have hL : Tendsto (fun n => L (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hb tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨S,hS,hKS⟩ := hk.image_closedBall_subset_compact 1
  obtain ⟨a,_,φ,hφ,ha⟩ := hS.tendsto_subseq (x := fun n => K (x n)) fun n =>
    hKS ⟨x n,by simp [mem_closedBall,hx],rfl⟩
  have hQ := (Q.continuous.tendsto 0).comp (hL.comp hφ.tendsto_atTop)
  have ht : Tendsto (i ∘ (x ∘ φ)) atTop (𝓝 a) := by
    simpa only [Function.comp_def,he,map_zero,add_zero] using ha.add hQ
  have hiso : Isometry i := isometry_iff_dist_eq.mpr fun u v => by
    rw [dist_eq_norm,← map_sub,hi,dist_eq_norm]
  have hc : CauchySeq (x ∘ φ) := by
    unfold CauchySeq
    rw [← hiso.isUniformInducing.cauchy_map_iff,map_map]
    exact ht.cauchySeq
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have hy0 : y = 0 := hl ((tendsto_nhds_unique ((L.continuous.tendsto y).comp hy)
    (hL.comp hφ.tendsto_atTop)).trans (map_zero L).symm)
  have hy1 : ‖y‖ = 1 := tendsto_nhds_unique hy.norm (by
    simpa only [Function.comp_apply,hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
  simp [hy0] at hy1

end Dust.Spectral
