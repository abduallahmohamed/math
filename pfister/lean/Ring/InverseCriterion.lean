import Ring.PairSolve
noncomputable section
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

theorem pair_range (ha : 1 < a-2) (hn : a ≤ 2*n) (j : ℤ) (hj : j ≤ 0) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    PairCompact b hn j →
    ∀ (Y : mirrorDisk h) (c : ℝ) (k : ℤ), (k = j ∨ k = 2-j) →
      waveMap h k Y.val = Y.val → ∃ z, symmetricOperator ha hn z = (Y,c) := by
  intro h b hc Y c k hk hy
  let V := clockDivide h Y.val
  have hv : V ∈ frequency h k := (frequency_iff h k V).mpr
    ⟨mirror_divide h _ Y.property,by unfold V; rw [wave_divide,hy]⟩
  obtain ⟨u,v,he⟩ : ∃ (u : frequency h j) (v : frequency h (2-j)), u.val + v.val = V := by
    rcases hk with rfl|rfl
    · exact ⟨⟨V,hv⟩,0,add_zero V⟩
    · exact ⟨0,⟨V,hv⟩,zero_add V⟩
  obtain ⟨z,t,hz⟩ := pair_solve ha hn j hj hc u v
  apply adjust_center ha hn Y c (z,t)
  apply Subtype.ext
  apply (clockEquiv h).symm.injective
  exact (normal_output ha hn z t).trans (hz.trans he)

/-- A finite list of compactness statements suffices for the full bounded inverse.
The frequency spaces themselves are not assumed finite dimensional. -/
theorem inverse_criterion (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∃ S : Finset ℤ, 0 ∈ S ∧ (∀ j ∈ S, j ≤ 0) ∧
      ((∀ j ∈ S, PairCompact b hn j) →
       ∃ L : (motionGraph h × ℝ) ≃L[ℝ] (mirrorDisk h × ℝ),
         ∀ z, L z = symmetricOperator ha hn z) := by
  intro h b
  obtain ⟨T,h0,hp,he⟩ := finite_reduction ha hn
  refine ⟨T.filter (· ≤ 0),Finset.mem_filter.mpr ⟨h0,le_rfl⟩,
    fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  intro hc
  have hs : Function.Surjective (symmetricOperator ha hn) := by
    apply he.mpr
    intro k hk Y
    have hw : waveMap h k (mirrorWave b k Y).val = (mirrorWave b k Y).val := by
      change waveMap h k (waveMap h k Y.val) = waveMap h k Y.val
      rw [wave_twice_disk,ite_eq_left rfl]
    by_cases h1 : k = 1
    · subst k
      exact radial_range ha hn _ _ hw
    by_cases hj : k ≤ 0
    · exact pair_range ha hn k hj (hc k (Finset.mem_filter.mpr ⟨hk,hj⟩)) _ _ k (Or.inl rfl) hw
    have hl : 2-k ≤ 0 := by omega
    exact pair_range ha hn (2-k) hl (hc _ (Finset.mem_filter.mpr ⟨hp k hk,hl⟩))
      _ _ k (Or.inr (by ring)) hw
  exact ⟨ContinuousLinearEquiv.ofBijective (symmetricOperator ha hn)
    (LinearMap.ker_eq_bot.mpr (symmetric_injective ha hn)) (LinearMap.range_eq_top.mpr hs),
    fun _ => rfl⟩

end Dust.Spectral
