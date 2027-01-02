import Ring.ReducedPrincipal

namespace Dust.Spectral.Spatial

/-- The quadratic part of reduced Ricci is homogeneous in the first metric jet. -/
theorem quad_transport {g H : Metric} {x y : Space} {s : ℝ}
    (he : ∀ d i j, partialD d (fun q => g q i j) x = s * partialD d (fun q => H q i j) y)
    (I : Tensor) (b c : Index) :
    quadRic g I b c x = s^2 * quadRic H I b c y := by
  have hd (d i j : Index) : metricD g d i j x = s * metricD H d i j y := he d i j
  have hl (l i j : Index) : lowerSlot g l i j x = s * lowerSlot H l i j y := by
    simp only [lowerSlot,hd]
    ring
  have hg (a l i : Index) : gaugeSlot g a l i x = s * gaugeSlot H a l i y := by
    change metricD g a l i x - metricD g i a l x / 2 =
      s * (metricD H a l i y - metricD H i a l y / 2)
    rw [hd,hd]
    ring
  have hi (d a l : Index) : invSlope g I d a l x = s * invSlope H I d a l y := by
    change -(∑ i, I a i * (∑ j, metricD g d i j x * I j l)) =
      s * (-(∑ i, I a i * (∑ j, metricD H d i j y * I j l)))
    simp only [hd,mul_neg,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hs (a l : Index) : slopePair g I a l b c x = s^2 * slopePair H I a l b c y := by
    simp only [slopePair,hi,hl,hg]
    ring
  have hΓ (i j k : Index) : slotGamma g I i j k x = s * slotGamma H I i j k y := by
    simp only [slotGamma,hl,Finset.mul_sum,mul_left_comm s]
  have hG (i : Index) : slotGauge g I i x = s * slotGauge H I i y := by
    simp only [slotGauge,hg,Finset.mul_sum,mul_left_comm s]
  have hp : gammaProducts g I b c x = s^2 * gammaProducts H I b c y := by
    simp only [gammaProducts,hΓ,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hq (i j : Index) : gaugeProducts g I i j x = s^2 * gaugeProducts H I i j y := by
    simp only [gaugeProducts,hΓ,hG,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [quadRic,hp,hq,hs,← Finset.mul_sum]
  ring

end Dust.Spectral.Spatial
