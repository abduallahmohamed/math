import Ring.VacuumModel

noncomputable section
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 700000

theorem shift_sum (L : ScalarOp) {S T : Space × Changes → Changes}
    (hs : ContDiffAt ℝ ∞ S (0,0)) (ht : ContDiffAt ℝ ∞ T (0,0))
    (hS : ‖fderiv ℝ (fun u => shiftMap ((2:ℝ) • L) S (0,u)) 0‖ < 1)
    (hT : ‖fderiv ℝ (fun u => shiftMap ((2:ℝ) • L) T (0,u)) 0‖ < 1) :
    ‖fderiv ℝ (fun u => shiftMap L (S + T) (0,u)) 0‖ < 1 := by
  let F := fun u => shiftMap ((2:ℝ) • L) S (0,u)
  let G := fun u => shiftMap ((2:ℝ) • L) T (0,u)
  have hp := hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:Space) (0:Changes)
  have hf : DifferentiableAt ℝ F 0 :=
    ((shift_map_smooth ((2:ℝ) • L) hs).differentiableAt (by simp)).comp 0 hp.differentiableAt
  have hg : DifferentiableAt ℝ G 0 :=
    ((shift_map_smooth ((2:ℝ) • L) ht).differentiableAt (by simp)).comp 0 hp.differentiableAt
  have he : (fun u => shiftMap L (S + T) (0,u)) = (2:ℝ)⁻¹ • (F + G) := by
    funext u d
    simp only [F,G,shiftMap,Pi.add_apply,Pi.smul_apply,smul_apply,
      map_add,← smul_add,inv_smul_smul₀ (show (2:ℝ) ≠ 0 by norm_num)]
  have hd := (hf.hasFDerivAt.add hg.hasFDerivAt).const_smul (2:ℝ)⁻¹
  rw [he,hd.fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  change ‖fderiv ℝ F 0‖ < 1 at hS
  change ‖fderiv ℝ G 0‖ < 1 at hT
  linarith [norm_add_le (fderiv ℝ F 0) (fderiv ℝ G 0)]

end Dust.Spectral.Spatial
