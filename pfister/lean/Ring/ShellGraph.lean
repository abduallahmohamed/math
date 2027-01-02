import Ring.ShellWindow
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 250000

open Filter Topology
variable {s : ℝ}

open Set

def shellSpace (hs : 3/2 < s) (q : ℕ) (r : ℝ) : Submodule ℝ (Coeff × Shells) where
  carrier := {z | ∀ j (p : Domain), 1 ≤ radial p.ofLp → radial p.ofLp ≤ 4 →
    sobolevEmbed hs (z.2 j) p = (dyad r j)^q • sobolevEmbed hs z.1 (dyad r j • p)}
  zero_mem' := by intro j p _ _; simp
  add_mem' := by
    intro z w hz hw j p hl hr
    simp [hz j p hl hr,hw j p hl hr,smul_add]
  smul_mem' := by
    intro c z hz j p hl hr
    simp [hz j p hl hr,mul_left_comm]

theorem shellSpace_closed (hs : 3/2 < s) (q : ℕ) (r : ℝ) :
    IsClosed (shellSpace hs q r : Set (Coeff × Shells)) := by
  change IsClosed {z : Coeff × Shells | ∀ j (p : Domain), 1 ≤ radial p.ofLp →
    radial p.ofLp ≤ 4 → sobolevEmbed hs (z.2 j) p =
      (dyad r j)^q • sobolevEmbed hs z.1 (dyad r j • p)}
  simp only [ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq ?_ ?_
  · exact (BoundedContinuousFunction.evalCLM ℝ p).continuous.comp
      ((sobolevEmbed hs).continuous.comp
        ((BoundedContinuousFunction.evalCLM ℝ j).continuous.comp continuous_snd))
  · exact (continuous_const (y := (dyad r j)^q)).smul ((BoundedContinuousFunction.evalCLM ℝ (dyad r j • p)).continuous.comp
      ((sobolevEmbed hs).continuous.comp (continuous_fst : Continuous (Prod.fst : Coeff × Shells → Coeff))))

instance shellSpace_complete (hs : 3/2 < s) (q : ℕ) (r : ℝ) :
    CompleteSpace (shellSpace hs q r) :=
  @IsClosed.completeSpace_coe _ _ _ _ (shellSpace_closed hs q r)

end Dust.Spectral.Spatial
