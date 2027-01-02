import Ring.FluxPole
import Ring.FluxProduct
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

open scoped ContDiff
open Real
variable {φ : Space → ℝ}

theorem flux_weak_three_c1 (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (hd : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∑ k : Fin 3, ∫ x, (∫ y, fluxKernel k (x-y) * b y) * partialD k.succ φ x) =
      -(4*π) * (∫ y, b y * φ y) := by
  have hi := flux_product_c1 hc mb hb hd hs
  have h (k : Fin 3) :
      (∫ x, (∫ y, fluxKernel k (x-y) * b y) * partialD k.succ φ x) =
        ∫ y, ∫ x, fluxPair b φ k (x,y) := by
    simp_rw [← integral_mul_const]
    exact integral_integral_swap (f:=fun x y => fluxPair b φ k (x,y)) (hi k)
  simp_rw [h]
  rw [← integral_finsetSum _ (fun k _ => (hi k).integral_prod_right),← integral_const_mul]
  apply integral_congr_ae
  have hall : ∀ᵐ y, ∀ k : Fin 3, Integrable (fun x => fluxPair b φ k (x,y)) :=
    ae_all_iff.mpr fun k => (hi k).prod_left_ae
  filter_upwards [hall] with y hy
  rw [← integral_finsetSum _ (fun k _ => hy k)]
  refine flux_pole_c1 hd hs y (b y) (integrable_finsetSum _ (fun k _ => hy k)) ?_
  intro x
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  unfold fluxPair
  exact mul_right_comm _ _ _

theorem flux_weak_three (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∑ k : Fin 3, ∫ x, (∫ y, fluxKernel k (x-y) * b y) * partialD k.succ φ x) =
      -(4*π) * (∫ y, b y * φ y) :=
  flux_weak_three_c1 hc mb hb (hd.of_le (by simp)) hs

end Dust.Spectral
