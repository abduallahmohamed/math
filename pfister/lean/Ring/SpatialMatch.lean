import Ring.SpatialDrift
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {s : ℝ}

theorem assemble_div (R : Fin 3 → Fin 3 → Row) (m : Mat) (x : Vec) :
    (assemble R m x).1 = ∑ i, R i i m x := by
  change (∑ i, R i i) m x = _
  simp [Fin.sum_univ_three]

theorem assemble_rot (R : Fin 3 → Fin 3 → Row) (m : Mat) (x : Vec) (i j : Fin 3) :
    (assemble R m x).2 i j = R j i m x - R i j m x := rfl

theorem strongRow_eq (hs : 3/2 < s-1) (m : Mat) (x : Vec) (i k : Fin 3) :
    strongRow hs i k m x = ∑ j, strongMul hs (m i j) (diff s j (x k)) := by
  unfold strongRow
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  rfl

theorem weakRow_eq (hs : 3/2 < s-1) (m : Mat) (x : Vec) (i k : Fin 3) :
    weakRow hs i k m x = ∑ j, diff 0 j (weakProduct hs (m i j) (x k)) := by
  unfold weakRow
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  rfl

def ColumnRule (hs : 3/2 < s-1) (m : Mat) : Prop :=
  ∀ (i : Fin 3) (x : Coeff),
    represent (s-1) (∑ j, strongMul hs (m i j) (diff s j x)) =
    ∑ j, D j (represent 0 (weakProduct hs (m i j) (lower (by linarith : 0 ≤ s) x)))

theorem match_rows (hs : 3/2 < s-1) (m : Mat) (hc : ColumnRule hs m) (x : Vec) :
    Matches s (assemble (strongRow hs) m x)
      (assemble (weakRow hs) m (includeVec (by linarith : 0 ≤ s) x)) := by
  have h (i k : Fin 3) : represent (s-1) (strongRow hs i k m x) =
      represent (0-1) (weakRow hs i k m (includeVec (by linarith : 0 ≤ s) x)) := by
    rw [strongRow_eq,weakRow_eq,hc,map_sum]
    simp only [diff_spec]
    rfl
  constructor
  · rw [assemble_div,assemble_div,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => h i i
  intro i j
  rw [assemble_rot,assemble_rot,map_sub,map_sub,h,h]

end Dust.Spectral.Spatial
