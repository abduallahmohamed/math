import Ring.TraceEnergy
import Ring.TraceChain

noncomputable section
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 400000

theorem trace_derivative {s t : ℝ} (ih : ∀ χ, TraceBound (s-1) (t-1) χ)
    (χ : TraceCut) (i : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Coeff) (f : Space → ℝ), LocalRep s x f →
      ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ y, LocalRep (t-1) y (partialD i.succ (χ.val * (f ∘ meridianPoint))) ∧
        ‖y‖ ≤ K * ‖x‖ := by
  obtain ⟨c,hc⟩ := trace_chain χ i
  obtain ⟨A,hA,h0⟩ := ih (χ.der i)
  unfold TraceBound at ih
  choose B hB h1 using fun j => ih (c j)
  have hs : s-1 ≤ s := by linarith
  refine ⟨A * ‖lower hs‖ + ∑ j, B j * ‖diff s j‖,
    add_nonneg (mul_nonneg hA (norm_nonneg _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (norm_nonneg _)),?_⟩
  intro x f hx hf hk
  obtain ⟨a,ha,na⟩ := h0 _ f (rep_lower hx hs) hf hk
  choose b hb nb using fun j => h1 j _ _ (rep_diff hx (hf.of_le (by simp)) hk j)
    (smooth_stationary_partial hf j.succ) (hk.fderiv_apply ℝ _)
  rw [hc f hf]
  refine ⟨a + ∑ j, b j, rep_add ha (rep_sum hb),?_⟩
  rw [add_mul, Finset.sum_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [mul_assoc]
    exact na.trans (mul_le_mul_of_nonneg_left ((lower hs).le_opNorm x) hA)
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact (nb j).trans (mul_le_mul_of_nonneg_left ((diff s j).le_opNorm x) (hB j))

end Dust.Spectral.Spatial
