import Ring.RealPair

noncomputable section
open MeasureTheory Dust.Finite
namespace Dust.Spectral

/-- Integrating |f|² ≤ K |f| gives a square-integrable representative in label coordinates. -/
theorem compact_rep {f : XY → ℝ} {K : ℝ} (hi : Integrable f) (hb : ∀ p, ‖f p‖ ≤ K) :
    ∃ x : Coeff, IsRealRep x f := by
  have h : MemLp f 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
    apply (hi.norm.const_mul K).mono' (hi.aestronglyMeasurable.norm.pow 2)
    filter_upwards with p
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)
  have hc : MemLp (fun p => (f (xy p) : ℂ)) 2 volume :=
    (h.comp_measurePreserving xy_volume).ofReal
  exact ⟨hc.toLp _, hc.coeFn_toLp⟩

end Dust.Spectral
#print axioms Dust.Spectral.compact_rep
