import Ring.BranchLift
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {b : E → Index → Index → weightedSource hs r}

abbrev SourceArray (hs : 3/2 < s-1) (r : ℝ) := Index → Index → weightedSource hs r

def CompactMatter (hs : 3/2 < s-1) (r : ℝ) (x : E) (u : E → Motion hs)
    (δ : E → ℝ) (ε : ℝ) (t : E → ℝ) (W : E → XY → XY) (b : E → SourceArray hs r) :=
  ∀ i j, ∃ A : E → Coeff, ContDiffAt ℝ ∞ A x ∧
    ∀ᶠ y in 𝓝 x,
    let F := fun p => spatialMatterRhs (δ y) ε (t y) (W y)
        (physicalBranch hs r (u y) (b y)) (movedPoint (canonicalChart hs) (u y) p) i j
    (∀ p : Domain, sobolevEmbed hs (A y) p = (F p.ofLp : ℂ)) ∧
      ∀ p, r ≤ radial p → F p = 0

theorem branch_rhs {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}
    (hr : 1 ≤ r) (hu : LocalMotion hs r x u) (hb : ContDiffAt ℝ ∞ b x)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hm : CompactMatter hs r x u δ ε t W b) :
    ∃ A : E → SourceArray hs r, ContDiffAt ℝ ∞ A x ∧
      (∀ᶠ y in 𝓝 x, branchMetric hs r (u y) (A y) =
        einsteinSource (δ y) ε (t y) (W y) (physicalBranch hs r (u y) (b y))) ∧
      ∀ y z, (∀ i j, amplitude hs r (A y i j) = amplitude hs r (A z i j)) → A y = A z := by
  apply branch_lift (F := fun y =>
    einsteinSource (δ y) ε (t y) (W y) (physicalBranch hs r (u y) (b y))) hr hu
  intro i j
  have hg := gravity_patch (b := b) hr hu
    (fun k l => contDiffAt_pi.mp (contDiffAt_pi.mp hb k) l) hd h0 ε t W i j
  obtain ⟨A,ha,hA⟩ := hm i j
  let F := fun y p => spatialMatterRhs (δ y) ε (t y) (W y)
    (physicalBranch hs r (u y) (b y)) (movedPoint (canonicalChart hs) (u y) p) i j
  apply (hg.add (compact_patch (f := F) hr ha hA)).congr
  filter_upwards with y
  funext p
  simp [F]

end Dust.Spectral.Spatial
