import Ring.BranchLimits
import Ring.QuadraticSources

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {s r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {hs : 3/2 < s-1} {x : E} {u : E → Motion hs}
  {b : E → Index → Index → weightedSource hs r}

private theorem stationary_partial (f : Space → ℝ) : partialD 0 f = fun _ => 0 := by
  have h : spacePart (basis 0) = 0 := by ext i; simp [spacePart,basis]
  funext y
  simp [partialD,h]

private theorem branch_zero (q : ℕ) : LocalPatch hs q r x (fun _ _ => 0) := by
  refine ⟨fun _ => 0,contDiffAt_const,?_⟩
  filter_upwards with y
  simp [Patch,OnRing,rescale]

/-- Differentiate the physical metric first, then evaluate in moving coordinates. -/
theorem branch_patches (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    (hb : ∀ i j, ContDiffAt ℝ ∞ (fun y => b y i j) x) :
    let G := fun y => poissonMetric (branchMetric hs r (u y) (b y))
    let P := fun y => movedPoint (canonicalChart hs) (u y)
    (∀ i j, LocalPatch hs 1 r x (fun y p => G y (P y p) i j)) ∧
    (∀ d i j, LocalPatch hs 2 r x (fun y p => partialD d (fun z => G y z i j) (P y p))) ∧
    (∀ a k i j, LocalPatch hs 3 r x
      (fun y p => partialD a (partialD k (fun z => G y z i j)) (P y p))) := by
  intro G P
  refine ⟨fun i j => ?_,?_,?_⟩
  · exact hu.lift (hb i j) (q := 1) (F := fun v c => pulledNewton hs v c.val.1)
      (patch_newton hs hr)
  · intro d i j
    cases d using Fin.cases with
    | zero =>
      simp only [stationary_partial]
      exact branch_zero 2
    | succ d =>
      exact hu.lift (hb i j) (q := 2) (F := atGradient hs r d) (patch_gradient hs hr d)
  intro a k i j
  cases a using Fin.cases with
  | zero =>
    simp only [stationary_partial]
    exact branch_zero 3
  | succ a =>
    cases k using Fin.cases with
    | zero =>
      simp only [stationary_partial]
      have hz : partialD a.succ (fun _ => 0) = fun _ => 0 := by funext z; simp [partialD]
      simp only [hz]
      exact branch_zero 3
    | succ k =>
      exact hu.lift (hb i j) (q := 3) (F := atHessian hs r k a) (patch_hessian hs hr k a)

end Dust.Spectral.Spatial
