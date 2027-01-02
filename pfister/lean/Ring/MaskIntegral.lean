import Ring.MaskOrders

open Dust.Finite Real Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace Dust.Spectral

lemma joint_integrable {f : XY × XY → ℝ}
    (hf : ∀ p : XY × XY, p.2 ∈ closedRegion 2 → ContDiffAt ℝ ∞ f p)
    (n : ℕ) (μ : Measure XY) [IsFiniteMeasure μ] (x : XY) :
    IntegrableOn (fun y => iteratedFDeriv ℝ n f (x,y)) (closedRegion 2) μ := by
  apply ContinuousOn.integrableOn_compact (compact_closedRegion 2)
  intro y hy
  have hc := (hf (x,y) hy).continuousAt_iteratedFDeriv (k := n) (by simp)
  exact (hc.comp (f := fun z : XY => (x,z)) (x := y)
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-- The mass bound only has to hold on the source disk. The same thickness
threshold works for every finite measure satisfying it and every target. -/
theorem masked_integral_orders {a b : ℝ} (hu : a^2+b^2 ≤ 1)
    (hr : ∀ e : ℝ, 0 < e → e ≤ 1/24 → ∀ p : XY × XY, p.2 ∈ closedRegion 2 →
      ContDiffAt ℝ ∞ (masked (fun r => sample id (radialPart e a b) r.2 r.1)) p)
    (hf : ∀ p : XY × XY, p.2 ∈ closedRegion 2 → ContDiffAt ℝ ∞ (masked (flatPair a b)) p)
    (n : ℕ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (μ : Measure XY) [IsFiniteMeasure μ],
      μ.real (closedRegion 2) ≤ M → ∀ x : XY,
      ‖(∫ y in closedRegion 2, iteratedFDeriv ℝ n
        (masked (fun r => sample id (radialPart e a b) r.2 r.1)) (x,y) ∂μ) -
        (∫ y in closedRegion 2, iteratedFDeriv ℝ n (masked (flatPair a b)) (x,y) ∂μ)‖ < δ := by
  have hpos : 0 < δ/(M+1) := by positivity
  filter_upwards [masked_orders hu n hpos, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))]
    with e he he0 he1
  intro μ hμ hm x
  rw [← integral_sub (joint_integrable (hr e he0 he1.le) n μ x) (joint_integrable hf n μ x)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _)
    (fun y hy => (he (x,y) hy).le)) ?_
  calc
    _ < δ/(M+1)*(M+1) := mul_lt_mul_of_pos_left (by linarith) hpos
    _ = δ := div_mul_cancel₀ δ (by positivity)

end Dust.Spectral
#print axioms Dust.Spectral.masked_integral_orders
