import Ring.CovariantBase
import Ring.GaugeLower
noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000

def divRow (I : Tensor) (D : Index → Tensor) (i : Index) :=
  ∑ a, ∑ b, I a b * D a b i

theorem cycle_contraction (I : Tensor) (D : Index → Tensor) (T : Index → Index → Index → Tensor)
    (hs : ∀ a b, I a b = I b a)
    (hr : ∀ i k b, (∑ a, T i a k a b) = D i b k)
    (hk : ∀ i j k, T i j k * I + I * (T i j k)ᵀ = 0)
    (hf : ∀ i j k, T i j k = -T i k j)
    (hc : ∀ i j k, T i j k + T j k i + T k i j = 0)
    (i : Index) : divRow I D i = matContract I (D i) / 2 := by
  have h₁ : (∑ k, ∑ a, (T i a k * I) a k) = matContract I (D i) := by
    unfold matContract
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    symm
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul,hr,mul_comm]
  have h₂ : (∑ k, ∑ a, (T a k i * I) a k) = -divRow I D i := by
    rw [Finset.sum_comm,divRow,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he (k : Index) : T a k i * I = -(I * (T a k i)ᵀ) :=
      eq_neg_of_add_eq_zero_left (hk a k i)
    simp_rw [he]
    simp only [Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum,hr]
  have h₃ : (∑ k, ∑ a, (T k i a * I) a k) = -divRow I D i := by
    rw [divRow,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [hf k i]
    simp only [neg_mul,Matrix.neg_apply,Matrix.mul_apply,Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul,hr,hs b k,mul_comm]
  have h : (∑ k, ∑ a, ((T i a k + T a k i + T k i a) * I) a k) = 0 := by simp [hc]
  simp only [Matrix.add_mul,Matrix.add_apply,Finset.sum_add_distrib,h₁,h₂,h₃] at h
  linarith

theorem trace_div_cancel (I : Tensor) (D : Index → Tensor) (b : Index)
    (hs : ∀ a c, I a c = I c a)
    (h : ∀ i, divRow I D i = matContract I (D i) / 2) :
    (∑ a, (I * D a * Iᵀ - (matContract I (D a) / 2) • I) a b) = 0 := by
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← h,hs b i]
  rfl

lemma divUpper_matrix (F : Dust.Fields) (R : Dust.Fields.Components) (b : Index) (x : Space) :
    F.divUpper R b x =
      ∑ a, covUp F (fun y => Matrix.of fun i j => R i j y) a x a b := by
  simp only [Dust.Fields.divUpper,covUp,matD,connMat,Matrix.of_apply,Matrix.add_apply,
    Matrix.mul_apply,Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_add_distrib,mul_comm (F.Γ b a _ x),add_assoc]

end Dust.Spectral
