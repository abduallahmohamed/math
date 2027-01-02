import Ring.SpatialMatch
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology Dust.Bootstrap
variable {s : ℝ} {n : ℕ}

def spatialSolve (hs : 3/2 < s-1) (hn : s ≤ 2*n) (z : Mat × Vec × Data) :=
  recoverField hn (assemble (strongRow hs) z.1) z.2.1 z.2.2

theorem spatialSolve_smooth (hs : 3/2 < s-1) (hn : s ≤ 2*n) (v : Vec) (a : Data) :
    ContDiffAt ℝ ∞ (spatialSolve hs hn) (0,v,a) := by
  unfold spatialSolve recoverField
  apply solve_contDiffAt
  · fun_prop
  · fun_prop
  · simp

theorem drift_small (hs : 3/2 < s-1) (n : ℕ) :
    ∀ᶠ m in 𝓝 (0 : Mat), ‖(high s n).comp (assemble (strongRow hs) m)‖ < 1 ∧
      ‖(high 0 n).comp (assemble (weakRow hs) m)‖ < 1 := by
  apply Eventually.and
  · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)

theorem spatialSolve_eq (hs : 3/2 < s-1) (hn : s ≤ 2*n) :
    ∀ᶠ m in 𝓝 (0 : Mat), ColumnRule hs m → ∀ (v : Vec) (a b : Data),
      Matches s a b → Equation v (assemble (weakRow hs) m v + b) →
      fields s (spatialSolve hs hn (m,v,a)) = fields 0 v := by
  filter_upwards [drift_small hs n] with m hm
  intro hc v a b hb he
  have h : 0 ≤ s := by linarith
  have e := transfer h hn hm.1 hm.2 (match_rows hs m hc) hb he
  funext i
  exact (include_spec h (spatialSolve hs hn (m,v,a)) i).symm.trans
    (congrArg (fun z : Vec => represent 0 (z i)) e)

end Dust.Spectral.Spatial
