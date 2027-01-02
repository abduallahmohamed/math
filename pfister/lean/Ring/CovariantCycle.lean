import Ring.CovariantBase
import Ring.GaugeLower
noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000
variable {F : Dust.Fields}
variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
    (hs : ∀ x i j, F.g x i j = F.g x j i)
    (hinv : ∀ x, F.g x * F.gi x = 1)

lemma curvature_flip (F : Dust.Fields) (j k : Index) (x : Space) :
    curvMat F j k x = -curvMat F k j x := by
  unfold curvMat
  abel

lemma exterior_flip (F : Dust.Fields) (i j k : Index) (x : Space) :
    curvExterior F i j k x = -curvExterior F i k j x := by
  have h : curvMat F j k = -curvMat F k j := funext (curvature_flip F j k)
  have hd : matD i (curvMat F j k) x = -matD i (curvMat F k j) x := by
    rw [h]
    ext a b
    simp [matD,partialD,fderiv_fun_neg]
  unfold curvExterior
  rw [hd,curvature_flip F j k,Matrix.mul_neg,Matrix.neg_mul]
  abel

lemma flip_sum (F : Dust.Fields) (a b c : Index) (x : Space) :
    (∑ l, F.Γ l a b x • curvMat F l c x) = -(∑ l, F.Γ l a b x • curvMat F c l x) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [curvature_flip F l c,smul_neg]

lemma covCurv_flip (F : Dust.Fields) (i j k : Index) (x : Space) :
    covCurv F i j k x = -covCurv F i k j x := by
  unfold covCurv
  rw [exterior_flip F i j k,flip_sum F i j k,flip_sum F i k j]
  abel

include hg hi hs in
theorem covCurv_cycle (i j k : Index) (x : Space) :
    covCurv F i j k x + covCurv F j k i x + covCurv F k i j x = 0 := by
  have hc (a b c : Index) : (∑ l, F.Γ l a b x • curvMat F l c x) =
      -(∑ l, F.Γ l b a x • curvMat F c l x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      rw [curvature_flip F l c,smul_neg,connMat_swap hs l a b]
  unfold covCurv
  rw [hc i j k,hc j k i,hc k i j,← bianchi_matrix hg hi i j k x]
  abel

end Dust.Spectral
