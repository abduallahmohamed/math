import Ring.SpatialAdjugate
import Ring.SpatialMotion
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {s : ℝ}

/-- det(I+Du) minus one, expanded along the first row. -/
def jacChange (hs : 3/2 < s-1) (u : Vec) :=
  diff s 0 (u 0) - correction hs u 0 0 -
    ∑ j, strongMul hs (diff s j (u 0)) (correction hs u 0 j)

def pushSource (hs : 3/2 < s-1) (u : Vec) (b : Coeff) :=
  b + strongMul hs (jacChange hs u) b

theorem source_smooth (hs : 3/2 < s-1) :
    ContDiff ℝ ∞ (fun z : Vec × Coeff => pushSource hs z.1 z.2) := by
  have := correction_smooth hs
  unfold pushSource jacChange
  simp only [Fin.sum_univ_three]
  fun_prop

private theorem det_row (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A 0 0 - (1 - (1+A).adjugate) 0 0 -
      (A 0 0 * (1 - (1+A).adjugate) 0 0 + A 0 1 * (1 - (1+A).adjugate) 1 0 +
        A 0 2 * (1 - (1+A).adjugate) 2 0) = (1 + A).det - 1 := by
  simp [Matrix.adjugate_fin_three,Matrix.det_fin_three]
  ring

theorem jac_eval (hs : 3/2 < s-1) (u : Vec) (p : Domain) :
    sobolevEmbed hs (jacChange hs u) p = (1 + gradientMatrix hs u p).det - 1 := by
  simp only [jacChange,Fin.sum_univ_three,map_sub,map_add,
    sub_apply,add_apply,strongMul_apply,
    correction_eval]
  exact det_row (gradientMatrix hs u p)

theorem source_eval (hs : 3/2 < s-1) (u : Vec) (b : Coeff) (p : Domain) :
    sobolevEmbed hs (pushSource hs u b) p =
      (1 + gradientMatrix hs u p).det * sobolevEmbed hs b p := by
  rw [pushSource,map_add,add_apply,strongMul_apply,jac_eval]
  ring

end Dust.Spectral.Spatial
