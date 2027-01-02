import Ring.TracePolar

noncomputable section
open Dust.Finite MeasureTheory Set
namespace Dust.Spectral.Spatial

/-- Extend the two-dimensional profile off the meridian with a compact cutoff
in the transverse coordinate, leaving the whole meridian unchanged. -/
theorem turn_polar {g : XY → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    {χ : Space → ℝ} (hd : Continuous χ) (ho : ∀ p, 4 ≤ radial p → χ p = 0)
    (M : ℝ) (hb : ∀ p, |χ p| ≤ M) :
    (∫ p : Space, (χ p * g (cylR p,p 2))^2) ≤
      M^2 * (2 * Real.pi * 4) * ∫ z : XY, g z^2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,one_pos,one_lt_two⟩
  let f := fun p : Space => g (p 0,p 2) * b (p 1)
  have hf : Continuous f :=
    (hg.comp ((continuous_apply 0).prodMk (continuous_apply 2))).mul
      (b.continuous.comp (continuous_apply 1))
  have hk : HasCompactSupport f := by
    let lift := fun z : XY × ℝ => (![z.1.1,z.2,z.1.2] : Space)
    have hl : Continuous lift := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp [lift] <;> fun_prop
    apply HasCompactSupport.of_support_subset_isCompact
      ((hc.isCompact.prod b.hasCompactSupport.isCompact).image hl)
    intro p hp
    have hn := mul_ne_zero_iff.mp (show g (p 0,p 2) * b (p 1) ≠ 0 from hp)
    refine ⟨((p 0,p 2),p 1),⟨subset_tsupport _ hn.1,subset_tsupport _ hn.2⟩,?_⟩
    funext i
    fin_cases i <;> rfl
  have h0 : b 0 = 1 := b.eventuallyEq_one.eq_of_nhds
  simpa [f,meridianPoint,h0] using polar_energy hf hk hd ho M hb

end Dust.Spectral.Spatial
