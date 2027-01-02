import Ring.MirrorJets

open Dust.RelMotion
namespace Dust.Spectral.Spatial
variable {U : Metric}

/-- Lowered connection and gauge slots have three free indices and one derivative. -/
private lemma mirror_lowerSlot (h : FieldMirror U) (l b c : Index) (x : Space) :
    lowerSlot U l b c (flipSpace x) =
      -(futureSign l * futureSign b * futureSign c) * lowerSlot U l b c x := by
  simp only [lowerSlot, metricD, h.partial]
  ring

private lemma mirror_gaugeSlot (h : FieldMirror U) (a l c : Index) (x : Space) :
    gaugeSlot U a l c (flipSpace x) =
      -(futureSign a * futureSign l * futureSign c) * gaugeSlot U a l c x := by
  simp only [gaugeSlot, h.partial]
  ring

private lemma mirror_invSlope (h : FieldMirror U) (I : Tensor) (d a l : Index) (x : Space) :
    invSlope U (reflectMetric I) d a l (flipSpace x) =
      -(futureSign d * futureSign a * futureSign l) * invSlope U I d a l x := by
  simp only [invSlope, reflectMetric, h.partial, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  simp only [future_sq, mul_one]

private lemma mirror_slopePair (h : FieldMirror U) (I : Tensor) (a l b c : Index) (x : Space) :
    slopePair U (reflectMetric I) a l b c (flipSpace x) =
      futureSign b * futureSign c * slopePair U I a l b c x := by
  simp only [slopePair, mirror_invSlope h, mirror_lowerSlot h, mirror_gaugeSlot h]
  ring_nf
  simp only [future_sq, mul_one, one_mul]

private lemma mirror_gamma (h : FieldMirror U) (I : Tensor) (a b c : Index) (x : Space) :
    slotGamma U (reflectMetric I) a b c (flipSpace x) =
      -(futureSign a * futureSign b * futureSign c) * slotGamma U I a b c x := by
  simp only [slotGamma, mirror_lowerSlot h, reflectMetric, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring_nf
  simp only [future_sq, mul_one]

private lemma mirror_gauge (h : FieldMirror U) (I : Tensor) (c : Index) (x : Space) :
    slotGauge U (reflectMetric I) c (flipSpace x) = -futureSign c * slotGauge U I c x := by
  simp only [slotGauge, mirror_gaugeSlot h, reflectMetric, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  ring_nf
  simp only [future_sq, mul_one, one_mul]

/-- Every summed sign occurs twice and cancels. The two free indices
therefore give the reflection law for the quadratic Ricci term. -/
theorem mirror_quad (h : FieldMirror U) (I : Tensor) (i j : Index) (x : Space) :
    quadRic U (reflectMetric I) i j (flipSpace x) =
      futureSign i * futureSign j * quadRic U I i j x := by
  have hp : gammaProducts U (reflectMetric I) i j (flipSpace x) =
      futureSign i * futureSign j * gammaProducts U I i j x := by
    simp only [gammaProducts, mirror_gamma h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    ring_nf
    simp only [future_sq, mul_one, one_mul]
  have hq (b c : Index) : gaugeProducts U (reflectMetric I) b c (flipSpace x) =
      futureSign b * futureSign c * gaugeProducts U I b c x := by
    simp only [gaugeProducts, mirror_gamma h, mirror_gauge h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
    simp only [future_sq, one_mul]
  simp only [quadRic, hp, hq, mirror_slopePair h, ← Finset.mul_sum]
  ring

end Dust.Spectral.Spatial
