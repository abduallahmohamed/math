import Ring.SpatialPiola
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {s : ℝ}

def gradientMatrix (hs : 3/2 < s-1) (u : Vec) (p : Domain) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => sobolevEmbed hs (diff s j (u i)) p

theorem correction_eval (hs : 3/2 < s-1) (u : Vec) (p : Domain) (i j : Fin 3) :
    sobolevEmbed hs (correction hs u i j) p =
      (1 - (1 + gradientMatrix hs u p).adjugate : Matrix (Fin 3) (Fin 3) ℂ) j i := by
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [correction,linearPart,minor,gradientMatrix,Matrix.one_apply,
      Fin.sum_univ_three,strongMul_apply,Fin.reduceFinMk] <;> ring

end Dust.Spectral.Spatial
