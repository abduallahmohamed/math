import Ring.BranchRhs
import Ring.SpatialClassical

noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial

variable {s r : ℝ}

/-- Each component of the physical branch is a classical solution of Poisson's
equation. This local regularity does not require the exterior chart condition. -/
theorem branch_classical (hs : 3/2 < s-1) (r : ℝ) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ b : SourceArray hs r, ∀ i j,
      ContDiff ℝ 2 (fun p => physicalBranch hs r u b p i j) ∧
      spaceLap (fun p => physicalBranch hs r u b p i j) =
        (fun p => branchMetric hs r u b p i j) := by
  filter_upwards [classical_poisson hs] with u hu
  intro b i j
  exact hu (b i j).val.1

theorem branch_twice (hs : 3/2 < s-1) (_hr : 1 ≤ r) :
    ∀ᶠ u in 𝓝 (0 : Motion hs),
      (∀ p, r/2 ≤ radial p → (canonicalChart hs).u u p = 0) →
      ∀ b : SourceArray hs r, ∀ i j, ContDiff ℝ 2 (fun p => physicalBranch hs r u b p i j) := by
  filter_upwards [branch_classical hs r] with u hu
  exact fun _ b i j => (hu b i j).1

end Dust.Spectral.Spatial
