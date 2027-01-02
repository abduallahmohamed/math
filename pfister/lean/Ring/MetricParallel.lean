import Ring.CovariantBase
import Ring.MetricCompatibility

noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
variable {F : Dust.Fields}

theorem metric_parallel (hs : ∀ x i j, F.g x i j = F.g x j i)
    (hinv : ∀ x, F.g x * F.gi x = 1) (i : Index) (x : Space) :
    covLow F F.g i x = 0 := by
  ext a b
  simp only [covLow,matD,connMat,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.of_apply,Matrix.zero_apply,F.metric_compatibility hs x (hinv x),Finset.sum_add_distrib]
  simp_rw [mul_comm (F.Γ _ i a x) (F.g x _ b)]
  abel

theorem inverse_parallel
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
    (hs : ∀ x i j, F.g x i j = F.g x j i)
    (hinv : ∀ x, F.g x * F.gi x = 1) (i : Index) (x : Space) :
    covUp F F.gi i x = 0 := by
  have hl := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Index)).mp (hinv x)
  have hd : matD i F.g x = (connMat F i x)ᵀ * F.g x + F.g x * connMat F i x := by
    have h := metric_parallel hs hinv i x
    unfold covLow at h
    rw [sub_sub,sub_eq_zero] at h
    exact h
  have hz : matD i (fun y => F.g y * F.gi y) x = 0 := by
    rw [funext hinv]
    ext a b
    simp [matD,partialD]
  rw [matD_mul hg hi,hd,add_mul,mul_assoc _ (F.g x),hinv,mul_one,
    mul_assoc (F.g x)] at hz
  have he := congrArg (fun T : Tensor => F.gi x * T) hz
  simp only [mul_add,← mul_assoc,hl,one_mul,mul_zero] at he
  unfold covUp
  rw [← he]
  abel

end Dust.Spectral
