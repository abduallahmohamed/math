import Ring.FreeAgreement
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open Dust.RelMotion
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {δ ε t : ℝ} {W Y V : XY → XY} {wgt : XY → ℝ} {H : Metric}

variable {a b : ℝ}

theorem free_lower_law (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) (q : FreeArgs ba)
    (hw : ChartOK W) (hy : ChartOK Y)
    (hc : EqOn W (freePosition ba q) (closedRegion 2))
    (hd : EqOn Y (freePosition bb (freeLower ba bb h q)) (closedRegion 2))
    (δ ε t : ℝ) (B : Metric) :
    FreeLaw ba δ ε t W q B ↔ FreeLaw bb δ ε t Y (freeLower ba bb h q) B := by
  have ha : 1 < a := by linarith
  have hb : 1 < b := by linarith
  have he : EqOn W Y (closedRegion 2) := fun x hx =>
    (hc hx).trans ((lowerVector_value ha hb h (diskArgs ba q.1).1 hx).symm.trans (hd hx).symm)
  have hv : EqOn (freeVelocity ba q) (freeVelocity bb (freeLower ba bb h q)) (closedRegion 2) :=
    fun x hx => (lowerVector_value ha hb h q.2 hx).symm
  have hs : Function.support (freeWeight ba q) ⊆ closedRegion (3/2) := by
    intro x hx
    by_contra hn
    exact hx ((diskArgs ba q.1).2.property x hn)
  have eq : freeWeight bb (freeLower ba bb h q) = freeWeight ba q :=
    lower_weight_value ba bb (by linarith) (diskArgs ba q.1).2
  unfold FreeLaw freeSource
  rw [eq,independent_agree hw hy he hv hs]

end Dust.Spectral.Spatial
