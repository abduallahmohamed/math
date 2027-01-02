import Ring.HOperator

namespace Dust.Spectral.Spatial

variable {r : ℝ} (χ : ShiftCut r)

private theorem hB_select (i : Index) (f : Index → HVal) :
    (∑ j, hMul (hB χ 0 i j) (f j)) = f i := by
  have hw (j : Index) : wSpatial 0 j = 0 := by
    cases j using Fin.cases <;> simp
  rw [Finset.sum_eq_single i]
  · simp [hB, hw, basis, hMul_apply, hConst]
  · intro j _ hji
    simp [hB, hw, basis, hji]
  · simp

theorem h_second_zero (a : ZoomData) (u : Changes) (d e i j : Index) :
    hSecond χ a 0 u d e i j = hHess a u d e i j := by
  have hw (k : Index) : wSpatial 0 k = 0 := by
    cases k using Fin.cases <;> simp
  simp only [hSecond, hBD, hw, zero_smul, neg_zero, map_zero, zero_apply, zero_add]
  rw [hB_select, hB_select]

theorem h_rhs_zero (u : Changes) (i j : Index) :
    hRhs χ 0 0 u i j = 0 := by
  have ha : hArg 0 u = 0 := by
    funext i j
    simp [hArg]
  simp [hRhs,ha,h_second_zero]

theorem h_op_zero (c : Coeff) (u : Changes) : hVacuum χ c 0 (0,u) = 0 := by
  funext d
  simp [hVacuum,h_rhs_zero]

end Dust.Spectral.Spatial
