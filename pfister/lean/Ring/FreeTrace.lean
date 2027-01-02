import Ring.VelocityTrace
import Ring.VelocitySplit
import Ring.ForceInputs
import Ring.ForceChain
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open ForceLevels
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {a b : ℝ}

def FreeTrace (bb : 1 < b-1) (U : XY → XY) (p : XY) (q : FreeArgs bb) : Prop :=
  let hb : 1 < b := by linarith
  (∀ x ∈ closedRegion 2, deform (vectorValue hb (diskArgs bb q.1).1) x = deform U (x+p)) ∧
  (∀ x, weightValue bb (diskArgs bb q.1).2 x = density (x+p)) ∧
  (∀ x ∈ closedRegion 2, vectorValue hb q.2 x = sectionVelocity U (x+p))

def FreeForce (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (D : (motionGraph (show 1 < b by linarith) × ℝ) →L[ℝ]
      (DiskOutput (show 1 < b by linarith) × ℝ)) (U G : XY → XY) : Prop :=
  let ha : 1 < a := by linarith
  let hb : 1 < b := by linarith
  ∃ (f : FreeArgs bb → DiskVector hb) (g : FreeArgs ba → DiskVector ha),
    (∀ x, rad x < 2 → ∀ᶠ p in 𝓝 (0:XY), ∀ q, FreeTrace bb U p q →
      vectorValue hb (f q) x = G (x+p)) ∧
    ∀ q r, FreeTrace bb U 0 q → FreeTrace ba U 0 r →
      ContDiffAt ℝ ∞ f q ∧ ContDiffAt ℝ ∞ g r ∧
      (∀ᶠ z in 𝓝 r, f (freeLower ba bb h z) = lowerVector ha hb h (g z)) ∧
      ∀ w : motionGraph hb × ℝ, w.2 = 0 → ∃ v : DiskVector hb,
        (∀ x, rad x < 2 → vectorValue hb v x =
          Real.sqrt (speedSq x) • vectorValue hb (graphVelocity hb w.1) x) ∧
        fderiv ℝ f q (changeShape bb w.1.val.1,v) =
          diskResult hb (D w).1 - clockTimes hb w.1.val.2

end Dust.Spectral.Spatial
