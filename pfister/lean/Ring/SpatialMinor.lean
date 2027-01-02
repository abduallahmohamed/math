import Ring.SpatialSolenoidal
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {s : ℝ}

def minor (hs : 3/2 < s-1) (x y : Coeff) (j k : Fin 3) :=
  strongMul hs (diff s j x) (diff s k y) - strongMul hs (diff s k x) (diff s j y)

def primitive (hs : 3/2 < s-1) (x y : Coeff) (j : Fin 3) :=
  represent (s-1) (strongMul hs (diff s j x) (lower (by linarith : s-1 ≤ s) y))

theorem minor_identity (hs : 3/2 < s-1) (x y : Coeff) (j k : Fin 3) :
    represent (s-1) (minor hs x y j k) =
    D k (primitive hs x y j) - D j (primitive hs x y k) := by
  let u := lower (by linarith : s-1 ≤ s) y
  have hd (l : Fin 3) : D l (represent (s-1) u) = represent (s-1) (diff s l y) := by
    unfold u
    rw [lower_spec,diff_spec]
  have hc : D k (represent (s-1) (diff s j x)) + D j (represent (s-1) (-diff s k x)) +
      D k (represent (s-1) 0) = 0 := by
    rw [map_neg,map_zero,diff_spec,diff_spec]
    simp [D,lineDerivOp_neg,commute k j]
  have he := column_rule hs (axes k) (axes j) (axes k) (diff s j x) (-diff s k x) 0
    u (diff s k y) (diff s j y) (diff s k y) hc (hd k) (hd j) (hd k)
  simpa [primitive,minor,D,u,sub_eq_add_neg,lineDerivOp_neg] using he.symm

theorem minor_div (hs : 3/2 < s-1) (x y : Coeff) :
    D 0 (represent (s-1) (minor hs x y 1 2)) +
    D 1 (represent (s-1) (minor hs x y 2 0)) +
    D 2 (represent (s-1) (minor hs x y 0 1)) = 0 := by
  rw [minor_identity,minor_identity,minor_identity]
  simp only [D,sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg]
  rw [commute 0 2,commute 0 1,commute 1 2]
  abel

end Dust.Spectral.Spatial
