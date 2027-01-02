import Ring.SpatialPiola
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ} {n : ℕ}

def motionSolve (hs : 3/2 < s-1) (hn : s ≤ 2*n) (z : Vec × Vec × Data) :=
  spatialSolve hs hn (correction hs z.1,z.2)

theorem motion_smooth (hs : 3/2 < s-1) (hn : s ≤ 2*n) (v : Vec) (a : Data) :
    ContDiffAt ℝ ∞ (motionSolve hs hn) (0,v,a) := by
  let F := fun z : Vec × Vec × Data => (correction hs z.1,z.2)
  have hc : ContDiff ℝ ∞ F := ((correction_smooth hs).comp contDiff_fst).prodMk contDiff_snd
  have h : ContDiffAt ℝ ∞ (spatialSolve hs hn) (F (0,v,a)) := by
    simpa only [F,correction_zero] using spatialSolve_smooth hs hn v a
  exact h.comp _ hc.contDiffAt

theorem motion_recovery (hs : 3/2 < s-1) (hn : s ≤ 2*n) :
    ∀ᶠ u in 𝓝 (0 : Vec), ∀ (v : Vec) (a b : Data),
      Matches s a b → Equation v (assemble (weakRow hs) (correction hs u) v + b) →
      fields s (motionSolve hs hn (u,v,a)) = fields 0 v := by
  have ht : Tendsto (correction hs) (𝓝 0) (𝓝 0) := by
    simpa only [correction_zero] using (correction_smooth hs).continuous.tendsto 0
  filter_upwards [ht.eventually (solenoidal_recovery hs hn)] with u hu
  exact hu (correction_solenoidal hs u)

end Dust.Spectral.Spatial
