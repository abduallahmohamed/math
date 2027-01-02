import Ring.MetricCalculus
import Ring.GaugeLower
import Ring.InverseSlope
noncomputable section
open scoped ContDiff
open ContinuousLinearMap
namespace Dust.Spectral
set_option maxHeartbeats 900000
variable {g : Metric} {f : Fields}

variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
include hg

lemma gaugeSlot_smooth (a l c : Index) : ContDiff ℝ ∞ (gaugeSlot g a l c) :=
  (metricD_smooth hg a l c).sub ((metricD_smooth hg c a l).div_const 2)

lemma gaugeSlot_partial (b a l c : Index) (x : Space) :
    partialD b (gaugeSlot g a l c) x =
      metricDD g b a l c x - metricDD g b c a l x / 2 := by
  have h (i j k : Index) := ((metricD_smooth hg i j k).differentiable (by simp) x).hasFDerivAt
  have hd := (h a l c).fun_sub ((h c a l).mul_const (2:ℝ)⁻¹)
  change partialD b (fun z => metricD g a l c z - metricD g c a l z / 2) x = _
  unfold metricDD partialD
  simp only [div_eq_mul_inv]
  rw [hd.fderiv]
  simp [mul_comm]

lemma principal_cancel (hs : ∀ x i j, g x i j = g x j i)
    (a l b c : Index) (x : Space) :
    partialD a (lowerSlot g l b c) x - partialD c (lowerSlot g l b a) x -
      (partialD b (gaugeSlot g a l c) x + partialD c (gaugeSlot g l a b) x) / 2 =
      -metricDD g a l b c x / 2 := by
  have sym (u v i j : Index) : metricDD g u v i j x = metricDD g u v j i x := by
    unfold metricDD metricD
    rw [show (fun y => g y i j) = (fun y => g y j i) from funext fun y => hs y i j]
  rw [lowerSlot_partial hg,lowerSlot_partial hg,gaugeSlot_partial hg,gaugeSlot_partial hg,
    metricDD_swap hg a b,metricDD_swap hg a c,metricDD_swap hg b c,
    sym c b a l,sym c l b a]
  ring

def slopePair (g : Metric) (I : Tensor) (a l b c : Index) (x : Space) :=
  invSlope g I a a l x * lowerSlot g l b c x -
  invSlope g I c a l x * lowerSlot g l b a x -
  (invSlope g I b a l x * gaugeSlot g a l c x +
   invSlope g I c a l x * gaugeSlot g l a b x) / 2

end Dust.Spectral
