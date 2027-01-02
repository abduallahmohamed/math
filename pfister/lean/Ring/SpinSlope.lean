import Ring.SpinJet
import Ring.SpinSum
import Ring.InverseSlope

noncomputable section
open Matrix
namespace Dust.Spectral
variable {U I : Metric}

private def jetMatrix (U : Metric) (d : Index) (x : Space) : Tensor :=
  Matrix.of fun j k => partialD d (fun p => U p j k) x

private lemma slope_matrix (U : Metric) (A : Tensor) (x : Space) (d a l : Index) :
    invSlope U A d a l x = -(A * (jetMatrix U d x * A)) a l := by
  simp only [invSlope,Matrix.mul_apply,jetMatrix,Matrix.of_apply]

private lemma rotated_entry (θ : ℝ) (A : Tensor) (a l : Index) :
    ((spinFrame θ)ᵀ * (A * spinFrame θ)) a l =
      spinSum θ a (fun j => spinSum θ l (fun k => A j k)) := by
  simp only [Matrix.mul_apply,transpose_apply,spinFrame,Matrix.of_apply,spinSum]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·)
    (Finset.sum_congr rfl fun k _ => mul_comm _ _)

private lemma rotated_product (θ : ℝ) (A B : Tensor) :
    ((spinFrame θ)ᵀ * (A * spinFrame θ)) * ((spinFrame θ)ᵀ * (B * spinFrame θ)) =
      (spinFrame θ)ᵀ * (A * B * spinFrame θ) := by
  have h := mul_eq_one_comm.mp (spinFrame_orthogonal θ)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (spinFrame θ),h,Matrix.one_mul]

private lemma rotated_jet (ha : AxialMetric U)
    (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j)) (θ : ℝ) (x : Space) (d : Index) :
    jetMatrix U d x = ∑ i, liftSpin θ (basis d) i •
      ((spinFrame θ)ᵀ * (jetMatrix U i (spin θ x) * spinFrame θ)) := by
  ext a l
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,rotated_entry,
    spinSum,Finset.mul_sum,jetMatrix,Matrix.of_apply]
  exact (spin_jet_one ha hu θ x d a l).symm

theorem invSlope_spin (ha : AxialMetric U)
    (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j)) (hi : AxialMetric I)
    (θ : ℝ) (x : Space) (d a l : Index) :
    invSlope U (I x) d a l x = spinSum θ d (fun i => spinSum θ a (fun j =>
      spinSum θ l (fun k => invSlope U (I (spin θ x)) i j k (spin θ x)))) := by
  rw [slope_matrix,rotated_jet ha hu θ x d,← axial_iff_frame.mp hi θ x]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    rotated_product,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,rotated_entry,
    slope_matrix,spinSum,mul_neg,Finset.sum_neg_distrib]

end Dust.Spectral
