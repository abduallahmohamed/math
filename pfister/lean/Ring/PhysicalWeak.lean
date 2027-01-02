import Ring.FluxWeakThree
import Ring.MovingNewton
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Real
variable {C : ℝ} {b φ : Space → ℝ}

theorem physical_partial (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (k : Fin 3) (x : Space) :
    partialD k.succ (physicalNewton b) x = (∫ y, fluxKernel k (x-y) * b y) / (4*π) := by
  have hs : ContDiff ℝ 1 (physicalNewton b) := (raw_c1 hc mb hb).neg.div_const (4*π)
  have h := rawPotential_line hc mb hb x k
  unfold HasLineDerivAt at h
  have he := h.neg.div_const (4*π)
  rw [neg_neg] at he
  exact ((hs.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (axisStep k)).unique he

theorem physical_div (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (hd : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∑ k : Fin 3, ∫ x, partialD k.succ (physicalNewton b) x * partialD k.succ φ x) =
      -(∫ y, b y * φ y) := by
  simp_rw [physical_partial hc mb hb,div_mul_eq_mul_div,integral_div]
  rw [← Finset.sum_div,flux_weak_three_c1 hc mb hb hd hs]
  field_simp

end Dust.Spectral
