import Ring.WeakPoisson
import Ring.TranslateProbe
import Ring.PairL1
import Ring.Superpose

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite
variable {L C k M ε : ℝ} {F G : Scalar} {f : ℝ × ℝ → ℝ}

theorem translated_source (hL : 0 < L) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (h : Source L C k F G) (hf : ContDiff ℝ 1 f)
    (hu : ∀ p, ‖fderiv ℝ f p (1,0)‖ ≤ M) (hv : ∀ p, ‖fderiv ℝ f p (0,1)‖ ≤ M)
    {y : ℝ × ℝ} (hz : ∀ p : ℝ × ℝ, L^2 ≤ (p.1-y.1)^2 + (p.2-y.2)^2 → f p = 0) :
    Integrable (testPair F G y f) ∧
    (∫ p, ‖testPair F G y f p‖) ≤ L*(2*π)*(C*M+C*M) ∧
    (∫ p, testPair F G y f p) = -(2*π*(k*f y)) := by
  let g := fun p => f (p+y)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.add contDiff_const)
  have h0 (t : ℝ) : g (L*cos t,L*sin t) = 0 := by
    apply hz
    simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_right]
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have hs := source_test hL hc h hg h0
  obtain ⟨ha,hb,hd⟩ := translate_probe (F := F) (G := G) hz
  refine ⟨ha hs.1, ?_, ?_⟩
  · rw [hd]
    have d (v : ℝ × ℝ) : Continuous (fun p => fderiv ℝ g p v) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    refine pairing_L1 (u := fun x z => fderiv ℝ g (x,z) (1,0))
      (v := fun x z => fderiv ℝ g (x,z) (0,1)) hL hc hm h (d _) (d _) ?_ ?_
    · intro x z
      unfold g
      rw [fderiv_comp_add_right]
      exact hu _
    · intro x z
      unfold g
      rw [fderiv_comp_add_right]
      exact hv _
  · rw [hb]
    have e : g (0,0) = f y := by change f (0+y) = _; rw [zero_add]
    exact hs.2.trans (by rw [e])

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Y : α → ℝ × ℝ}

theorem measure_source {U V : α → Scalar} (hL : 0 < L) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (h : ∀ i, Source L C k (U i) (V i)) (hf : ContDiff ℝ 1 f)
    (hu : ∀ p, ‖fderiv ℝ f p (1,0)‖ ≤ M) (hv : ∀ p, ‖fderiv ℝ f p (0,1)‖ ≤ M)
    (hz : ∀ i, ∀ p : ℝ × ℝ, L^2 ≤ (p.1-(Y i).1)^2 + (p.2-(Y i).2)^2 → f p = 0)
    (ht : StronglyMeasurable (Function.uncurry (fun i => testPair (U i) (V i) (Y i) f))) :
    (∫ p, ∫ i, testPair (U i) (V i) (Y i) f p ∂μ) = -(2*π*(k*∫ i, f (Y i) ∂μ)) := by
  have hh (i : α) := translated_source hL hc hm (h i) hf hu hv (hz i)
  have integral := (superpose (μ := μ) ht (fun i => (hh i).1)
    (fun i => (hh i).2.1) (fun i => (hh i).2.2)).2
  rw [integral, integral_neg, integral_const_mul, integral_const_mul]
end Dust.Finite
#print axioms Dust.Finite.measure_source
