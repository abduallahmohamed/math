import Ring.TrialBounds
import Ring.AxisIsolation

noncomputable section
open Matrix Real
namespace Dust.Spectral
set_option maxHeartbeats 800000

def spinFrame (θ : ℝ) : Tensor := Matrix.of fun i j => liftSpin θ (basis j) i

theorem spinFrame_mul (θ : ℝ) (v : Vec) : spinFrame θ *ᵥ v = liftSpin θ v := by
  funext i
  fin_cases i <;>
    norm_num [mulVec,dotProduct,Index,Fin.sum_univ_four,spinFrame,basis,liftSpin,
      spacePart,spin,rotation,xy,Pi.single_apply]
  ring

private theorem pair_dot (g : Tensor) (v w : Vec) :
    pairing g v w = v ⬝ᵥ (g *ᵥ w) := by
  simp only [pairing,mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem spinFrame_pair (θ : ℝ) (g : Tensor) (v w : Vec) :
    pairing ((spinFrame θ)ᵀ * (g * spinFrame θ)) v w =
      pairing g (liftSpin θ v) (liftSpin θ w) := by
  rw [pair_dot,pair_dot,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    vecMul_transpose,spinFrame_mul,spinFrame_mul]

theorem spinFrame_orthogonal (θ : ℝ) : (spinFrame θ)ᵀ * spinFrame θ = 1 := by
  have h (v w : Vec) : pairing 1 (liftSpin θ v) (liftSpin θ w) = pairing 1 v w := by
    rw [pair_dot,pair_dot,one_mulVec,one_mulVec]
    simp [dotProduct,Index,Fin.sum_univ_four,liftSpin,spacePart,spin,rotation,xy]
    linear_combination (v 1 * w 1 + v 2 * w 2) * cos_sq_add_sin_sq θ
  ext i j
  simpa only [one_mul,pairing_basis,h] using spinFrame_pair θ 1 (basis i) (basis j)

theorem axial_iff_frame {g : Metric} : AxialMetric g ↔
    ∀ θ x, (spinFrame θ)ᵀ * (g (spin θ x) * spinFrame θ) = g x := by
  constructor
  · intro h θ x
    ext i j
    simpa only [pairing_basis,h θ x] using spinFrame_pair θ (g (spin θ x)) (basis i) (basis j)
  intro h θ x v w
  rw [← spinFrame_pair,h θ x]

theorem AxialMetric.inverse {g : Metric} (hg : AxialMetric g) :
    AxialMetric (fun x => (g x)⁻¹) := by
  apply axial_iff_frame.mpr
  intro θ x
  have h := congrArg (fun M : Tensor => M⁻¹) (axial_iff_frame.mp hg θ x)
  have ho := spinFrame_orthogonal θ
  simpa only [Matrix.mul_inv_rev,Matrix.inv_eq_left_inv ho,Matrix.inv_eq_right_inv ho,
    Matrix.mul_assoc] using h

theorem candidate_gi_axial {U : Metric} (ha : AxialMetric U)
    (δ ε t : ℝ) (W : Finite.XY → Finite.XY) :
    AxialMetric (candidate δ ε t W U).gi :=
  (trial_axial ha δ).inverse

end Dust.Spectral
