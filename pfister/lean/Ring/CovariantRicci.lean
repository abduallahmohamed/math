import Ring.CovariantBase

noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000

variable {F : Dust.Fields}
variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
    (hs : ∀ x i j, F.g x i j = F.g x j i)
include hg hi

private lemma smooth_curv_entry (a k b d : Index) :
    ContDiff ℝ ∞ (fun x => curvMat F a k x b d) := by
  have hc := connMat_smooth hg hi
  have hm (i j : Index) : ContDiff ℝ ∞ (fun x => (connMat F i x * connMat F j x) b d) := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (hc i b l).mul (hc j l d)
  exact (((smooth_stationary_partial (hc k b d) a).sub
    (smooth_stationary_partial (hc a b d) k)).add (hm a k)).sub (hm k a)

include hs

theorem ricMat_smooth (b k : Index) : ContDiff ℝ ∞ (fun x => ricMat F x b k) := by
  simp only [ricMat, Matrix.of_apply, ← curv_ric hs]
  exact ContDiff.sum fun a _ => smooth_curv_entry hg hi a k a b

/-- Covariant differentiation commutes with the contraction defining Ricci.
The connection terms for the two contracted slots cancel after swapping sums. -/
theorem covCurv_ric (i k : Index) (x : Space) (b : Index) :
    (∑ a, covCurv F i a k x a b) = covLow F (ricMat F) i x b k := by
  have hd : (∑ a, matD i (curvMat F a k) x a b) = matD i (ricMat F) x b k := by
    simp only [matD,ricMat,Matrix.of_apply,← curv_ric hs]
    exact (slot_sum (v := fun a y => curvMat F a k y a b)
      (fun a => smooth_curv_entry hg hi a k a b) i x).symm
  have hx : (∑ a, ∑ l, connMat F i x a l * curvMat F a k x l b) =
      ∑ a, ∑ l, F.Γ l i a x * curvMat F l k x a b := by
    rw [Finset.sum_comm]
    rfl
  have hy : (∑ a, ∑ l, curvMat F a k x a l * connMat F i x l b) =
      ∑ l, connMat F i x l b * ricMat F x l k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul,curv_ric hs,mul_comm]
    rfl
  have hz : (∑ a, ∑ l, F.Γ l i k x * curvMat F a l x a b) =
      ∑ l, ricMat F x b l * connMat F i x l k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum,curv_ric hs,mul_comm]
    rfl
  simp only [covCurv,covLow,curvExterior,Matrix.sub_apply,Matrix.add_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hd,hx,hy,hz]
  ring

end Dust.Spectral
