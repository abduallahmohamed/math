import Ring.CovariantBase

noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000

private theorem skew_sum {G : Tensor} (c : Index → ℝ) (A : Index → Tensor)
    (h : ∀ l, A l * G + G * (A l)ᵀ = 0) :
    (∑ l, c l • A l) * G + G * (∑ l, c l • A l)ᵀ = 0 := by
  rw [Matrix.sum_mul,Matrix.transpose_sum,Matrix.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro l _
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_add,h,smul_zero]

private theorem skew_sub {G A B : Tensor} (ha : A * G + G * Aᵀ = 0)
    (hb : B * G + G * Bᵀ = 0) : (A-B) * G + G * (A-B)ᵀ = 0 := by
  rw [Matrix.transpose_sub,sub_mul,mul_sub]
  calc
    _ = (A * G + G * Aᵀ) - (B * G + G * Bᵀ) := by abel
    _ = 0 := by rw [ha,hb,sub_zero]

private theorem skew_commutator {G R A dG dR : Tensor}
    (hp : dG + A * G + G * Aᵀ = 0) (hk : R * G + G * Rᵀ = 0)
    (hd : dR * G + R * dG = -(dG * Rᵀ + G * dRᵀ)) :
    (dR + A * R - R * A) * G + G * (dR + A * R - R * A)ᵀ = 0 := by
  rw [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul]
  calc
    _ = ((dR * G + R * dG) + (dG * Rᵀ + G * dRᵀ)) +
        A * (R * G + G * Rᵀ) + (R * G + G * Rᵀ) * Aᵀ -
        R * (dG + A * G + G * Aᵀ) - (dG + A * G + G * Aᵀ) * Rᵀ := by noncomm_ring
    _ = 0 := by rw [hd,hp,hk]; simp

variable {F : Dust.Fields}
variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
include hg hi

lemma curv_entry_diff (j k a b : Index) :
    ContDiff ℝ ∞ (fun x => curvMat F j k x a b) := by
  have hc := connMat_smooth hg hi
  have hm (u v : Index) : ContDiff ℝ ∞ (fun x => (connMat F u x * connMat F v x) a b) := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (hc u a l).mul (hc v l b)
  exact (((smooth_stationary_partial (hc k a b) j).sub
    (smooth_stationary_partial (hc j a b) k)).add (hm j k)).sub (hm k j)

theorem covCurv_skew (hp : ∀ i x, covUp F F.gi i x = 0)
    (hk : ∀ j k x, curvMat F j k x * F.gi x + F.gi x * (curvMat F j k x)ᵀ = 0)
    (i j k : Index) (x : Space) :
    covCurv F i j k x * F.gi x + F.gi x * (covCurv F i j k x)ᵀ = 0 := by
  have he : (fun y => curvMat F j k y * F.gi y) =
      fun y => -(F.gi y * (curvMat F j k y)ᵀ) :=
    funext fun y => eq_neg_of_add_eq_zero_left (hk j k y)
  have hd : matD i (fun y => curvMat F j k y * F.gi y) x =
      -matD i (fun y => F.gi y * (curvMat F j k y)ᵀ) x := by
    rw [he]
    ext a b
    simp [matD,partialD,fderiv_fun_neg]
  have hc := curv_entry_diff hg hi j k
  have ht (a b : Index) : ContDiff ℝ ∞ (fun y => (curvMat F j k y)ᵀ a b) := hc b a
  rw [matD_mul hc hi,matD_mul hi ht] at hd
  exact skew_sub (skew_sub (skew_commutator (hp i x) (hk j k x) hd)
    (skew_sum _ _ (fun l => hk l k x))) (skew_sum _ _ (fun l => hk j l x))

end Dust.Spectral
