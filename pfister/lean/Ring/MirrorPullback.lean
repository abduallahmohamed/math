import Ring.MirrorSpace
import Ring.MirrorLabels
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

theorem tube_pullback_mirror (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hmw : ∀ᶠ y in 𝓝 x, ChartMirror (W y)) :
    ∀ᶠ y in 𝓝 x, ∀ b : SourceArray hs r,
      FieldMirror (branchMetric hs r (u y) b) ↔ b ∈ mirrorSpace hs r := by
  have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  have hx := hmw.self_of_nhds
  have hb₀ := hw.self_of_nhds.1
  filter_upwards [hw,hmw,hv.eventually (moved_regular (canonicalChart hs)),
    hv.eventually (movingDensity_apply (canonicalChart hs))] with y h hy hreg hm
  intro b
  change _ ↔ FieldMirror (branchMetric hs r 0 b)
  let J := movedPoint (canonicalChart hs) (u y)
  have hj (p : Space) : J (flipSpace p) = flipSpace (J p) := by
    unfold J
    rw [h.2.2,h.2.2,revolve_flip ε (hx.undo_flip hb₀),revolve_flip ε hy.deform_flip]
  have hb (p : Space) : branchMetric hs r (u y) b (J p) = branchMetric hs r 0 b p := by
    apply Matrix.ext
    intro i j
    have hz := (movingDensity_apply (canonicalChart hs)).self_of_nhds
      (amplitude hs r (b i j)) p
    simp only [movedPoint,map_zero,Pi.zero_apply,add_zero] at hz
    exact (hm _ _).trans hz.symm
  constructor
  · intro hm' p
    rw [← hb,← hb p,hj,hm']
  · intro hm' q
    obtain ⟨p,hp⟩ := hreg.1.surjective q
    change J p = q at hp
    rw [← hp,← hj,hb,hb,hm']

end Dust.Spectral.Spatial
