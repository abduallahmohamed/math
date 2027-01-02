import Ring.CompareField
import Ring.ChartLaws
import Ring.RechartSource

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {s ε : ℝ} {hs : 3/2 < s-1}
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : E} {p : P} {ι : P → E} {W : E → XY → XY} {Z : P → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion fourthOrder} {u : P → Motion hs}
    {ψ : E → SourceArray fourthOrder 8} {φ : P → SourceArray hs 8}

/-- Compare the physical sources after expressing both solutions in the
same third-order chart. Only the labels on the disk have to agree. -/
theorem compare_orders [CompleteSpace E]
    (low : SolvedTube fourthOrder 8 ε x W δ τ v ψ)
    (high : SolvedTube hs 8 ε p Z (δ ∘ ι) (τ ∘ ι) u φ)
    (hi : ContDiffAt ℝ ∞ ι p) (hι : ι p = x)
    (hbase : Z p = W x) (heq : ∀ y, EqOn (Z y) (W (ι y)) (closedRegion 2))
    (ha : 5 ≤ s) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x) :
    ∀ᶠ y in 𝓝 p, branchMetric hs 8 (u y) (φ y) =
      branchMetric fourthOrder 8 (v (ι y)) (ψ (ι y)) := by
  have ht : Tendsto ι (𝓝 p) (𝓝 x) := hι ▸ hi.continuousAt.tendsto
  have hv : LocalMotion fourthOrder 8 p (v ∘ ι) := by
    refine ⟨ContDiffAt.comp p ?_ hi,?_,ht.eventually low.motion.2.2⟩
    · rw [hι]
      exact low.motion.1
    · rw [Function.comp_apply,hι,low.motion.2.1]
  obtain ⟨c,hc,hC⟩ := rechart_source ha high.motion hv high.smooth
  have h34 : (3:ℝ) ≤ 4 := by norm_num
  have h3s : 3 ≤ s := by linarith
  let w := fun y => lowerMotion fourthOrder thirdOrder h34 (v y)
  let b := fun y => lowerArray fourthOrder h34 (ψ (ι y))
  have hb : Tendsto b (𝓝 p) (𝓝 (lowerArray fourthOrder h34 (ψ x))) :=
    (lowerArray fourthOrder h34).continuous.continuousAt.tendsto.comp
      (low.smooth.continuousAt.tendsto.comp ht)
  have ha₀ : branchMetric thirdOrder 8 0 (lowerArray fourthOrder h34 (ψ x)) =
      sourceLimit ε (W x) := by
    simpa only [map_zero] using (lowerArray_metric fourthOrder h34 0 (ψ x)).trans low.limit
  have hd₀ : branchMetric thirdOrder 8 0 (lowerArray hs h3s (φ p)) =
      sourceLimit ε (W x) := by
    rw [← hbase]
    simpa only [map_zero] using (lowerArray_metric hs h3s 0 (φ p)).trans high.limit
  have hB : ∀ᶠ y in 𝓝 p, SourceLaw (δ (ι y)) ε (τ (ι y)) (W (ι y))
      (branchMetric thirdOrder 8 (w (ι y)) (b y)) := by
    filter_upwards [ht.eventually low.law] with y hy
    unfold w b
    rw [lowerArray_metric]
    exact hy
  have hC' : ∀ᶠ y in 𝓝 p, SourceLaw (δ (ι y)) ε (τ (ι y)) (W (ι y))
      (branchMetric thirdOrder 8 (w (ι y)) (c y)) := by
    filter_upwards [high.labels,ht.eventually low.labels,high.law,hC] with y hy hz hys hyc
    change branchMetric thirdOrder 8 (w (ι y)) (c y) = _ at hyc
    rw [hyc]
    exact chart_source he ⟨hy.1,hy.2.1⟩ ⟨hz.1,hz.2.1⟩ (heq y) hys
  have hg := lower_geometry he low.baseline low.geometry
  have h := compare_field (by norm_num) he low.baseline (low.motion.lower thirdOrder h34)
    (low.labels.lower thirdOrder h34) hd h0 hl ⟨3,by norm_num⟩ hg ha₀ ht hb hc hd₀ hB hC'
  filter_upwards [h,hC] with y hy hyc
  exact hyc.symm.trans (hy.symm.trans (lowerArray_metric fourthOrder h34 _ _))

end Dust.Spectral.Spatial
