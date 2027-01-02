import Ring.ExtendedBranch

noncomputable section
open Dust.Bootstrap
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ}
set_option maxHeartbeats 1300000

def divSolve (hr : 1 < r-1) (B : Op) (z : Shape × Coeff × Pair) : Pair :=
  solve (B.comp (shapeOp hr z.1)) (B (forceCoord hr z.1 z.2.1 z.2.2))

theorem div_smooth {hr : 1 < r-1} (B : Op) (z : Shape × Coeff × Pair)
    (hz : ‖radiusOp hr z.1‖ < 1) (ha : ‖B‖ * ‖shapeOp hr z.1‖ < 1) :
    ContDiffAt ℝ ∞ (divSolve hr B) z := by
  have hA : ContDiffAt ℝ ∞ (fun y : Shape × Coeff × Pair => B.comp (shapeOp hr y.1)) z :=
    (contDiffAt_const (c := B)).clm_comp
      ((shapeOp_smooth hz).comp (f := fun y : Shape × Coeff × Pair => y.1) z contDiffAt_fst)
  have hF : ContDiffAt ℝ ∞ (fun y : Shape × Coeff × Pair => forceCoord hr y.1 y.2.1 y.2.2) z :=
    forceCoord_smooth hz z.2.1 z.2.2
  exact solve_contDiffAt hA (B.contDiff.contDiffAt.comp z hF)
    ((B.opNorm_comp_le (shapeOp hr z.1)).trans_lt ha)

theorem div_solve_eq {hr : 1 < r-1} (B : Op) (z : Shape × Coeff × Pair)
    (ha : ‖B‖ * ‖shapeOp hr z.1‖ < 1) (y : Pair) (hb : B ((lAction r).op y) = y)
    (hy : (lAction r).op y = shapeOp hr z.1 y + forceCoord hr z.1 z.2.1 z.2.2) :
    divSolve hr B z = y := by
  rw [hy,map_add] at hb
  symm
  apply solve_unique ((B.opNorm_comp_le (shapeOp hr z.1)).trans_lt ha)
  change y - B (shapeOp hr z.1 y) = B (forceCoord hr z.1 z.2.1 z.2.2)
  exact sub_eq_of_eq_add' hb.symm

end Dust.Spectral
