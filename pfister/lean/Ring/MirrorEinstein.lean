import Ring.MirrorMatter
import Ring.MirrorQuad
import Ring.MirrorInverse
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

open Dust.RelMotion
variable {W : XY → XY} {U : Metric} {δ t : ℝ}
set_option maxHeartbeats 800000

theorem mirror_einstein (hw : ChartMirror W) (hb : Function.Bijective (deform W))
    (hd : ContDiff ℝ 1 W) (hu : FieldMirror U) (δ ε t : ℝ) :
    FieldMirror (einsteinSource δ ε t W U) := by
  intro x
  have hi : (candidate δ ε t W U).gi (flipSpace x) =
      reflectMetric ((candidate δ ε t W U).gi x) := by
    change (perturbed δ (U (flipSpace x)))⁻¹ = reflectMetric (perturbed δ (U x))⁻¹
    rw [hu,reflect_perturbed,mirror_inverse]
  have hf := mirror_trace hu Dust.flat
  rw [mirror_flat] at hf
  apply Matrix.ext
  intro i j
  change _ = futureSign i * futureSign j * einsteinSource δ ε t W U x i j
  dsimp only [einsteinSource]
  rw [hi,(mirror_matter hw hb hd hu δ ε t).apply,hf,mirror_trace hu,mirror_quad hu]
  ring

theorem mirror_limit (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart W)
    (hw : ChartMirror W) : FieldMirror (sourceLimit ε W) := by
  rw [← einsteinSource_zero he hy 0 0]
  exact mirror_einstein hw ⟨hy.small.left.injective,hy.small.right.surjective⟩
    (hy.smooth.of_le (by simp)) (by intro x; ext i j; simp [reflectMetric]) _ _ _

end Dust.Spectral.Spatial
