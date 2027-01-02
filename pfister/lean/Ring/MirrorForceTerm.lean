import Ring.MirrorJets
import Ring.MirrorInverse

open Dust.Finite Dust.RelMotion
namespace Dust.Spectral.Spatial
variable {U : Metric}

private lemma mirror_scaledΓ (h : FieldMirror U) (I : Tensor) (x : Space) (i j k : Index) :
    scaledΓ U (reflectMetric I) (flipSpace x) i j k =
      -(futureSign i * futureSign j * futureSign k) * scaledΓ U I x i j k := by
  simp only [scaledΓ, reflectMetric, h.partial, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring_nf
  simp [future_sq]

private lemma mirror_project (h : FieldMirror U) (I : Tensor) (x : Space) (v : Vec) (i : Index) :
    RelMotion.project (scaledΓ U (reflectMetric I) (flipSpace x)) (reflectFuture v) i =
      -futureSign i * RelMotion.project (scaledΓ U I x) v i := by
  simp only [RelMotion.project, mirror_scaledΓ h, reflectFuture,
    show futureSign 0 = 1 by rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring_nf
  simp [future_sq]

/-- The radial acceleration and centripetal term are unchanged, while
the vertical acceleration changes sign. -/
theorem mirror_force (h : FieldMirror U) (I : Tensor) (x : Space) (ε δ R b : ℝ) (V : XY) :
    RelMotion.force U (reflectMetric I) (flipSpace x) ε δ R b (reflectFlow V) =
      verticalFlip (RelMotion.force U I x ε δ R b V) := by
  simp only [RelMotion.force, reflect_velocity, mirror_project h, verticalFlip]
  simp [futureSign]

end Dust.Spectral.Spatial
