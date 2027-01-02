import Ring.GaugeSmooth

noncomputable section
open scoped ContDiff
namespace Dust.Spectral

def invSlope (g : Metric) (I : Tensor) (d a l : Index) (x : Space) :=
  -(∑ i, I a i * (∑ j, partialD d (fun y => g y i j) x * I j l))

private lemma partial_sum {A : Index → Space → ℝ} {x : Space}
    (ha : ∀ j, DifferentiableAt ℝ (A j) x) (d : Index) :
    partialD d (fun y => ∑ j, A j y) x = ∑ j, partialD d (A j) x := by
  unfold partialD
  rw [fderiv_fun_sum (A := A) (fun j _ => ha j)]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ (spacePart (basis d))) (fun j => fderiv ℝ (A j) x) Finset.univ

/-- Differentiate the inverse relation and contract with the inverse on the left. -/
theorem inverse_slope {f : Dust.Fields}
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => f.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => f.gi x i j))
    (hinv : ∀ x, f.g x * f.gi x = 1) (d a l : Index) (x : Space) :
    partialD d (fun y => f.gi y a l) x = invSlope f.g (f.gi x) d a l x := by
  have hrow (i : Index) :
      (∑ j, f.g x i j * partialD d (fun y => f.gi y j l) x) +
      (∑ j, partialD d (fun y => f.g y i j) x * f.gi x j l) = 0 := by
    have hid : (fun y => ∑ j, f.g y i j * f.gi y j l) = fun _ => (1 : Tensor) i l := by
      funext y
      rw [← Matrix.mul_apply,hinv]
    have hzero : partialD d (fun y => ∑ j, f.g y i j * f.gi y j l) x = 0 := by
      rw [hid]
      simp [partialD]
    have hg' (j : Index) := (hg i j).differentiable (by simp) x
    have hi' (j : Index) := (hi j l).differentiable (by simp) x
    rw [partial_sum (A:=fun j y => f.g y i j * f.gi y j l)
      (fun j => (hg' j).fun_mul (hi' j))] at hzero
    rw [← Finset.sum_add_distrib,← hzero]
    apply Finset.sum_congr rfl
    intro j _
    rw [partialD_prod (hg' j) (hi' j),mul_comm (f.gi x j l)]
  unfold invSlope
  apply eq_neg_of_add_eq_zero_left
  rw [← f.inv_contract (hinv x) a (fun j => partialD d (fun y => f.gi y j l) x),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← mul_add,hrow,mul_zero]

end Dust.Spectral
