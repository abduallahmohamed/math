import Ring.TubeMatter
import Ring.RevolveSpin
import Ring.PoissonAxial
import Ring.SourceSubspace
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY}

theorem tube_pullback_symmetry (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W) :
    ∀ᶠ y in 𝓝 x, ∀ b : SourceArray hs r,
      SourceSymmetry (branchMetric hs r (u y) b) ↔ b ∈ symmetrySpace hs r := by
  have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  filter_upwards [hw,hv.eventually (moved_regular (canonicalChart hs)),
    hv.eventually (movingDensity_apply (canonicalChart hs))] with y h hreg hm
  intro b
  change _ ↔ SourceSymmetry (branchMetric hs r 0 b)
  let J := movedPoint (canonicalChart hs) (u y)
  have hj (θ : ℝ) (p : Space) : J (spin θ p) = spin θ (J p) := by
    unfold J
    rw [h.2.2,h.2.2,revolve_spin,revolve_spin]
  have hb (p : Space) : branchMetric hs r (u y) b (J p) = branchMetric hs r 0 b p := by
    apply Matrix.ext
    intro i j
    have hz := (movingDensity_apply (canonicalChart hs)).self_of_nhds
      (amplitude hs r (b i j)) p
    simp only [movedPoint,map_zero,Pi.zero_apply,add_zero] at hz
    exact (hm _ _).trans hz.symm
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro p i j
      rw [← hb]
      exact h1 _ _ _
    · intro θ p v w
      rw [← hb,← hb p,hj]
      exact h2 _ _ _ _
  · rintro ⟨h1,h2⟩
    constructor
    · intro q i j
      obtain ⟨p,hp⟩ := hreg.1.surjective q
      change J p = q at hp
      rw [← hp,hb]
      exact h1 _ _ _
    · intro θ q v w
      obtain ⟨p,hp⟩ := hreg.1.surjective q
      change J p = q at hp
      rw [← hp,← hj,hb,hb]
      exact h2 _ _ _ _

end Dust.Spectral.Spatial
