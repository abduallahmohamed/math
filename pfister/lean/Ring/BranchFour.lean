import Ring.MovedFour
import Ring.NewtonFour
import Ring.BranchTwice

open Filter Topology
namespace Dust.Spectral.Spatial

theorem branch_four {s : ℝ} (hs : 3/2 < s-1) (ha : 3/2 < s-4) (r : ℝ) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ b : SourceArray hs r, ∀ i j,
      ContDiff ℝ 4 (fun p => physicalBranch hs r u b p i j) := by
  filter_upwards [moved_four hs ha,newton_four hs ha] with u hi hn
  intro b i j
  exact hn hi (b i j).val.1

end Dust.Spectral.Spatial
