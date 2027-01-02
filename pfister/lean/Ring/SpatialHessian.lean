import Ring.SpatialUndoEval
import Ring.SpatialHessianChain
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ}

def hessianSolve (hs : 3/2 < s-1) (z : Motion hs × sourceSpace hs) : Mat :=
  fun i j => undoRow hs j (z.1.val,gradientSolve hs z i)

theorem hessianSolve_smooth (hs : 3/2 < s-1) (b : sourceSpace hs) :
    ContDiffAt ℝ ∞ (hessianSolve hs) (0,b) := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have h := gradientSolve_smooth hs b
  let K := fun z : Motion hs × sourceSpace hs =>
    ((Motion hs).subtypeL z.1,gradientSolve hs z i)
  have hk : ContDiffAt ℝ ∞ K (0,b) := by
    unfold K
    apply ContDiffAt.prodMk
    · fun_prop
    · exact contDiffAt_pi.mp h i
  exact (undoRow_smooth hs j (gradientSolve hs (0,b) i)).comp (f := K) (0,b) hk

theorem hessianSolve_eq (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ (b : sourceSpace hs) (i j : Fin 3) (p : Domain),
      sobolevEmbed hs (hessianSolve hs (u,b) i j) p =
        (partialD j.succ (partialD i.succ
          (physicalNewton (movingDensity (canonicalChart hs) u b.val.1)))
            (movedPoint (canonicalChart hs) u p.ofLp) : ℂ) := by
  have ht : Tendsto (Motion hs).subtypeL (𝓝 0) (𝓝 0) := by
    simpa using (Motion hs).subtypeL.continuous.tendsto 0
  filter_upwards [ht.eventually (undo_eval hs),gradient_chain hs,moved_regular (canonicalChart hs)]
    with u hu hc hr
  intro b i j p
  have he := chart_of_values hs (canonicalChart hs) u u.val (real_values _ u)
  have hn : (1 + gradientMatrix hs u.val p).det ≠ 0 := by
    rw [chart_det he]
    exact_mod_cast (hr.2 p.ofLp).ne'
  exact hu (gradientSolve hs (u,b) i)
    (fun k => (partialD k.succ (partialD i.succ
      (physicalNewton (movingDensity (canonicalChart hs) u b.val.1)))
        (movedPoint (canonicalChart hs) u p.ofLp) : ℂ)) p hn (fun k => hc b i k p) j

end Dust.Spectral.Spatial
