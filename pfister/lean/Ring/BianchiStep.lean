import Ring.MetricCalculus
import Mathlib.Tactic.NoncommRing

noncomputable section
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
variable {F : Dust.Fields}

def connMat (F : Dust.Fields) (i : Index) (x : Space) : Tensor :=
  Matrix.of fun a b => F.Γ a i b x

def matD (i : Index) (A : Metric) (x : Space) : Tensor :=
  Matrix.of fun a b => partialD i (fun y => A y a b) x

def curvMat (F : Dust.Fields) (i j : Index) (x : Space) : Tensor :=
  matD i (connMat F j) x - matD j (connMat F i) x +
    connMat F i x * connMat F j x - connMat F j x * connMat F i x

def curvExterior (F : Dust.Fields) (i j k : Index) (x : Space) : Tensor :=
  matD i (curvMat F j k) x + connMat F i x * curvMat F j k x -
    curvMat F j k x * connMat F i x

theorem matD_swap {A : Metric} (h : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (i j : Index) (x : Space) :
    matD i (matD j A) x = matD j (matD i A) x := by
  ext a b
  exact metricDD_swap h i j a b x

theorem matD_mul {A B : Metric} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hb : ∀ i j, ContDiff ℝ ∞ (fun x => B x i j)) (i : Index) (x : Space) :
    matD i (fun y => A y * B y) x = matD i A x * B x + A x * matD i B x := by
  ext a b
  simp only [matD,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [slot_sum (v := fun l y => A y a l * B y l b) (fun l => (ha a l).mul (hb l b)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => slot_product (ha a l) (hb l b) i x

variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
include hg hi

lemma connMat_smooth (i a b : Index) :
    ContDiff ℝ ∞ (fun x => connMat F i x a b) := by
  change ContDiff ℝ ∞ (F.Γ a i b)
  unfold Fields.Γ
  apply ContDiff.div_const
  apply ContDiff.sum
  intro l _
  exact (hi a l).mul (((smooth_stationary_partial (hg l b) i).add
    (smooth_stationary_partial (hg l i) b)).sub (smooth_stationary_partial (hg i b) l))

lemma matD_curv (i j k : Index) (x : Space) :
    matD i (curvMat F j k) x =
      matD i (matD j (connMat F k)) x - matD i (matD k (connMat F j)) x +
      (matD i (connMat F j) x * connMat F k x + connMat F j x * matD i (connMat F k) x) -
      (matD i (connMat F k) x * connMat F j x + connMat F k x * matD i (connMat F j) x) := by
  have h := connMat_smooth hg hi
  rw [← matD_mul (h j) (h k),← matD_mul (h k) (h j)]
  ext a b
  have hd (u v : Index) := ((smooth_stationary_partial (h v a b) u).differentiable
    (by simp) x).hasFDerivAt
  have hp (u v : Index) : ContDiff ℝ ∞ (fun y => (connMat F u y * connMat F v y) a b) := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (h u a l).mul (h v l b)
  have hm (u v : Index) := ((hp u v).differentiable (by simp) x).hasFDerivAt
  have d := (((hd j k).fun_sub (hd k j)).fun_add (hm j k)).fun_sub (hm k j)
  simp only [matD,Matrix.of_apply,curvMat,Matrix.sub_apply,Matrix.add_apply,partialD]
  erw [d.fderiv]
  rfl

/-- Differential Bianchi identity for the stationary connection, prior to contraction. -/
theorem bianchi_matrix (i j k : Index) (x : Space) :
    curvExterior F i j k x + curvExterior F j k i x + curvExterior F k i j x = 0 := by
  have h := connMat_smooth hg hi
  unfold curvExterior
  rw [matD_curv hg hi,matD_curv hg hi,matD_curv hg hi,
    matD_swap (h k) i j,matD_swap (h j) i k,matD_swap (h i) j k]
  unfold curvMat
  noncomm_ring

omit hg hi in
lemma connMat_swap (hs : ∀ x i j, F.g x i j = F.g x j i) (a i j : Index) :
    F.Γ a i j = F.Γ a j i := by
  funext x
  unfold Fields.Γ
  rw [show (fun y => F.g y i j) = (fun y => F.g y j i) from funext fun y => hs y i j]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_comm]

omit hg hi in
theorem curv_ric (hs : ∀ x i j, F.g x i j = F.g x j i) (b c : Index) (x : Space) :
    (∑ a, curvMat F a c x a b) = F.ric b c x := by
  unfold Fields.ric
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [curvMat,matD,connMat,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,
    Matrix.mul_apply,Finset.sum_sub_distrib]
  rw [connMat_swap hs a c b,connMat_swap hs a a b]
  have h (l : Index) : F.Γ l c b x = F.Γ l b c x := by rw [connMat_swap hs l c b]
  have h' (l : Index) : F.Γ l a b x = F.Γ l b a x := by rw [connMat_swap hs l a b]
  simp_rw [h,h']
  ring

end Dust.Spectral
