import Ring.Moving

/-! Exact scaling around a source of radius S. The small-circle limit
reduces to the thin limit with effective thickness εr/S. -/
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Dust.Finite

variable {ε S a b x z r : ℝ}

theorem force_scale (hs : 0 < S) :
    r * S * force ε S a b (r*x) (r*z) = force (ε*r/S) 1 a b x z := by
  unfold force
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  have h : sep ε S (r*x) (r*z) t = S^2 * sep (ε*r/S) 1 x z t := by
    unfold sep
    field_simp
  dsimp only [component]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem residue (he : 0 < ε) (hs : 0 < S) (hab : a^2+b^2 ≤ 1) (hd : 0 < x^2+z^2) :
    Tendsto (fun r => r * force ε S a b (r*x) (r*z)) (𝓝[>] (0:ℝ))
      (𝓝 (((a*x+b*z)/(x^2+z^2))/S)) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ => ε*r/S) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (hi.const_mul ε).div_const S, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos (mul_pos he hr) hs
  apply (((force_limit (s := 0) hab hd).comp ht).div_const S).congr'
  apply Eventually.of_forall
  intro r
  simp only [Function.comp_apply, mul_zero, add_zero, ← force_scale hs]
  field_simp

end Dust.Finite
#print axioms Dust.Finite.force_scale
#print axioms Dust.Finite.residue
