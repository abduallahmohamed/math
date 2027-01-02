import Ring.SelectField
import Ring.CompareOrders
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


theorem select_rechart (ha : 5 ≤ s) (hu : LocalMotion hs 8 p u)
    (hv : LocalMotion fourthOrder 8 x v) (hφ : ContDiffAt ℝ ∞ φ p)
    {B : E → Metric} {L : E → Metric → Prop}
    (hl : SelectsField thirdOrder 8 x
      (fun y => lowerMotion fourthOrder thirdOrder (by norm_num) (v y)) B L)
    (he : branchMetric hs 8 0 (φ p) = B x) :
    ∀ᶠ y in 𝓝 (p,x), L y.2 (branchMetric hs 8 (u y.1) (φ y.1)) →
      branchMetric hs 8 (u y.1) (φ y.1) = B y.2 := by
  have tf : Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
  have ts : Tendsto Prod.snd (𝓝 (p,x)) (𝓝 x) := continuousAt_snd
  have hu' : LocalMotion hs 8 (p,x) (u ∘ Prod.fst) :=
    ⟨hu.1.comp _ contDiffAt_fst,hu.2.1,tf.eventually hu.2.2⟩
  have hv' : LocalMotion fourthOrder 8 (p,x) (v ∘ Prod.snd) :=
    ⟨hv.1.comp _ contDiffAt_snd,hv.2.1,ts.eventually hv.2.2⟩
  obtain ⟨c,hc,hC⟩ := rechart_source (φ:=φ ∘ Prod.fst) ha hu' hv' (hφ.comp _ contDiffAt_fst)
  have h3 : 3 ≤ s := by linarith
  let d := lowerArray hs h3 (φ p)
  have hd : branchMetric thirdOrder 8 0 d = B x := by
    simpa only [map_zero] using (lowerArray_metric hs h3 0 (φ p)).trans he
  have ht : Tendsto (fun y => (y.2,c y)) (𝓝 (p,x)) (𝓝 (x,d)) :=
    ts.prodMk_nhds hc
  filter_upwards [ht.eventually (hl d hd),hC] with y hy heq
  simp only [Function.comp_apply] at heq
  rw [← heq]
  exact hy

end Dust.Spectral.Spatial
