import Ring.SpatialHessianChain
import Ring.PoissonRecover
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {C : ℝ} {f : Space → ℝ}

theorem physical_laplace (hc : 0 ≤ C) (hm : Continuous f) (hw : ∀ y, |f y| ≤ C * massWeight y)
    (hu : ∀ k : Fin 3, ContDiff ℝ 1 (partialD k.succ (physicalNewton f))) :
    spaceLap (physicalNewton f) = f := by
  let u := physicalNewton f
  have hl : Continuous (spaceLap u) :=
    continuous_finsetSum _ fun k _ => partial_continuous (hu k) k
  funext x
  apply sub_eq_zero.mp
  refine poisson_test_zero (u := fun z => spaceLap u z - f z) (hl.sub hm) ?_ x
  intro φ hd hs
  have hφ := hd.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have h₁ : Integrable (fun z => spaceLap u z * φ z) :=
    (hl.mul hd.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h₂ : Integrable (fun z => f z * φ z) :=
    (hm.mul hd.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hi (k : Fin 3) : Integrable (fun z => partialD k.succ (partialD k.succ u) z * φ z) :=
    ((partial_continuous (hu k) k).mul hd.continuous).integrable_of_hasCompactSupport hs.mul_left
  have he (k : Fin 3) :
      (∫ z, partialD k.succ (partialD k.succ u) z * φ z) =
      -(∫ z, partialD k.succ u z * partialD k.succ φ z) := by
    have h := congrArg Neg.neg (shifted_parts (hu k) hφ hs k 0)
    simp only [neg_zero,add_zero,neg_neg] at h
    exact (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)).trans h.symm
  simp only [sub_mul]
  rw [integral_sub h₁ h₂,sub_eq_zero]
  simp only [spaceLap,Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [he]
  rw [Finset.sum_neg_distrib,physical_div hc hm hw hφ hs,neg_neg]

end Dust.Spectral
