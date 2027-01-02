import Ring.SpatialRule
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {s : ℝ} {n : ℕ}

def Solenoidal (s : ℝ) (m : Mat) : Prop :=
  ∀ i, div3 (fields (s-1) (m i)) = 0

theorem column_of_solenoidal (hs : 3/2 < s-1) {m : Mat} (hm : Solenoidal s m) :
    ColumnRule hs m := by
  intro i x
  let y := lower (by linarith : s-1 ≤ s) x
  have h : lower (by linarith : 0 ≤ s) x = lower (by linarith : 0 ≤ s-1) y := by
    apply represent_injective 0
    unfold y
    rw [lower_spec,lower_spec,lower_spec]
  have hd (j : Fin 3) : D j (represent (s-1) y) = represent (s-1) (diff s j x) := by
    unfold y
    rw [lower_spec,diff_spec]
  have he := hm i
  rw [div3,Fin.sum_univ_three] at he
  simp only [h,product_compat,Fin.sum_univ_three]
  exact (column_rule hs (axes 0) (axes 1) (axes 2) (m i 0) (m i 1) (m i 2)
    y (diff s 0 x) (diff s 1 x) (diff s 2 x) he (hd 0) (hd 1) (hd 2)).symm

open Filter Topology

theorem solenoidal_recovery (hs : 3/2 < s-1) (hn : s ≤ 2*n) :
    ∀ᶠ m in 𝓝 (0 : Mat), Solenoidal s m → ∀ (v : Vec) (a b : Data),
      Matches s a b → Equation v (assemble (weakRow hs) m v + b) →
      fields s (spatialSolve hs hn (m,v,a)) = fields 0 v := by
  filter_upwards [spatialSolve_eq hs hn] with m h
  exact fun hm => h (column_of_solenoidal hs hm)

end Dust.Spectral.Spatial
