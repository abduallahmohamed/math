import Ring.Finite
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

/-- Integration on a punctured disk in polar coordinates. The radial and
angular currents already include the polar coordinate factors. Only the inner
boundary contributes when the outer trace is zero and the seam is periodic. -/
theorem annulus {d L : ℝ} {A B U V : ℝ → ℝ → ℝ} (_hd : 0 < d) (hl : d < L)
    (ha : ∀ r ∈ Icc d L, ∀ t ∈ Icc 0 (2*π), HasDerivAt (fun s => A s t) (U r t) r)
    (hb : ∀ r ∈ Icc d L, ∀ t ∈ Icc 0 (2*π), HasDerivAt (B r) (V r t) t)
    (hc : ContinuousOn (Function.uncurry U) (Icc d L ×ˢ Icc 0 (2*π)))
    (hk : ContinuousOn (Function.uncurry V) (Icc d L ×ˢ Icc 0 (2*π)))
    (hp : ∀ r ∈ Icc d L, B r (2*π) = B r 0)
    (hz : ∀ t ∈ Icc 0 (2*π), A L t = 0) :
    (∫ r in Ioc d L, ∫ t in Ioc 0 (2*π), U r t + V r t) =
      -(∫ t in Ioc 0 (2*π), A d t) := by
  have hπ : 0 ≤ 2*π := by positivity
  have hint : Integrable (Function.uncurry U)
      ((volume.restrict (Ioc d L)).prod (volume.restrict (Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hrow {F : ℝ → ℝ → ℝ} (h : ContinuousOn (Function.uncurry F)
      (Icc d L ×ˢ Icc 0 (2*π))) (r : ℝ) (hr : r ∈ Icc d L) :
      ContinuousOn (F r) (Icc 0 (2*π)) :=
    h.comp (f := fun t => (r,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hr,ht⟩)
  calc
    _ = ∫ r in Ioc d L, ∫ t in Ioc 0 (2*π), U r t := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro r hr
      dsimp only
      have h := Ioc_subset_Icc_self hr
      have hw : (∫ t in Ioc 0 (2*π), V r t) = 0 := by
        rw [← intervalIntegral.integral_of_le hπ,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := B r)
            (by rw [uIcc_of_le hπ]; exact hb r h)
            (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hπ]; exact hrow hk r h),
          hp r h, sub_self]
      rw [integral_add ((hrow hc r h).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((hrow hk r h).integrableOn_Icc.mono_set Ioc_subset_Icc_self), hw, add_zero]
    _ = ∫ t in Ioc 0 (2*π), ∫ r in Ioc d L, U r t := integral_integral_swap hint
    _ = _ := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro t ht
      dsimp only
      have h := Ioc_subset_Icc_self ht
      have hv : ContinuousOn (fun r => U r t) (Icc d L) :=
        hc.comp (f := fun r => (r,t)) (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hr => ⟨hr,h⟩)
      rw [← intervalIntegral.integral_of_le hl.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => A r t)
          (by rw [uIcc_of_le hl.le]; exact fun r hr => ha r hr t h)
          (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hl.le]; exact hv),
        hz t h, zero_sub]

end Dust.Finite
#print axioms Dust.Finite.annulus
