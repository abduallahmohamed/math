import Ring.CovariantBase

noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000
variable {F : Dust.Fields}
variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
    (hp : ∀ i x, covUp F F.gi i x = 0)
include hg hi hp

lemma inverse_metric_second (j k : Index) (x : Space) :
    matD j (matD k F.gi) x =
      -(matD j (connMat F k) x * F.gi x + connMat F k x * matD j F.gi x) -
      (matD j F.gi x * (connMat F k x)ᵀ + F.gi x * (matD j (connMat F k) x)ᵀ) := by
  have h := connMat_smooth hg hi k
  have ht : ∀ a b, ContDiff ℝ ∞ (fun y => (connMat F k y)ᵀ a b) := fun a b => h b a
  have hs : matD j (fun y => (connMat F k y)ᵀ) x = (matD j (connMat F k) x)ᵀ := by
    ext a b
    rfl
  have hmul := matD_mul hi ht j x
  rw [hs] at hmul
  rw [← matD_mul h hi j x,← hmul]
  have he : matD k F.gi =
      (fun y => -(connMat F k y * F.gi y) - F.gi y * (connMat F k y)ᵀ) := by
    funext y
    have hy := hp k y
    unfold covUp at hy
    apply sub_eq_zero.mp
    refine Eq.trans ?_ hy
    abel
  rw [he]
  ext a b
  have hl : ContDiff ℝ ∞ (fun y => (connMat F k y * F.gi y) a b) := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (h a l).mul (hi l b)
  have hr : ContDiff ℝ ∞ (fun y => (F.gi y * (connMat F k y)ᵀ) a b) := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (hi a l).mul (ht l b)
  have hd := ((hl.differentiable (by simp) x).hasFDerivAt.fun_neg).fun_sub
    (hr.differentiable (by simp) x).hasFDerivAt
  simp only [matD,Matrix.of_apply,Matrix.sub_apply,Matrix.neg_apply,partialD]
  erw [hd.fderiv]
  rfl

theorem curvature_skew (j k : Index) (x : Space) :
    curvMat F j k x * F.gi x + F.gi x * (curvMat F j k x)ᵀ = 0 := by
  have he (i : Index) : matD i F.gi x =
      -(connMat F i x * F.gi x) - F.gi x * (connMat F i x)ᵀ := by
    have hy := hp i x
    unfold covUp at hy
    apply sub_eq_zero.mp
    refine Eq.trans ?_ hy
    abel
  have hd := sub_eq_zero.mpr (matD_swap hi k j x)
  rw [inverse_metric_second hg hi hp,inverse_metric_second hg hi hp,he,he] at hd
  refine Eq.trans ?_ hd
  simp only [curvMat,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_add]
  noncomm_ring

end Dust.Spectral
