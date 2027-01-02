import Ring.RicciSlot
import Ring.PrincipalTrace

noncomputable section
open scoped ContDiff
namespace Dust.Spectral
variable {g H : Metric} {s : ℝ}
    (he : ∀ x i j, g x i j = Dust.flat i j + s * H x i j)
    (hh : ∀ i j, ContDiff ℝ ∞ (fun x => H x i j))
include he hh

lemma metricD_scale (i j k : Index) (x : Space) :
    metricD g i j k x = s * metricD H i j k x := by
  simp only [metricD,partialD,he]
  rw [((((hh j k).differentiable (by simp) x).hasFDerivAt.const_mul s).const_add
    (Dust.flat j k)).fderiv]
  rfl

lemma lowerSlot_scale (l b c : Index) (x : Space) :
    lowerSlot g l b c x = s * lowerSlot H l b c x := by
  simp only [lowerSlot,metricD_scale he hh]
  ring

lemma gaugeSlot_scale (a l c : Index) (x : Space) :
    gaugeSlot g a l c x = s * gaugeSlot H a l c x := by
  change metricD g a l c x - metricD g c a l x / 2 =
    s * (metricD H a l c x - metricD H c a l x / 2)
  rw [metricD_scale he hh,metricD_scale he hh]
  ring

lemma invSlope_scale (I : Tensor) (d a l : Index) (x : Space) :
    invSlope g I d a l x = s * invSlope H I d a l x := by
  change -(∑ i, I a i * (∑ j, metricD g d i j x * I j l)) =
    s * (-(∑ i, I a i * (∑ j, metricD H d i j x * I j l)))
  simp only [metricD_scale he hh,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma slopePair_scale (I : Tensor) (a l b c : Index) (x : Space) :
    slopePair g I a l b c x = s^2 * slopePair H I a l b c x := by
  simp only [slopePair,invSlope_scale he hh,lowerSlot_scale he hh,gaugeSlot_scale he hh]
  ring

lemma traceD2_scale (I : Tensor) (b c : Index) (x : Space) :
    metricTraceD2 g I b c x = s * metricTraceD2 H I b c x := by
  simp only [metricTraceD2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  change I a l * partialD a (metricD g l b c) x = s * (I a l * partialD a (metricD H l b c) x)
  rw [show metricD g l b c = fun y => s * metricD H l b c y from
    funext (metricD_scale he hh l b c)]
  unfold partialD
  rw [(((metricD_smooth hh l b c).differentiable (by simp) x).hasFDerivAt.const_mul s).fderiv,
    mul_left_comm s]
  rfl

end Dust.Spectral
