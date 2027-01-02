import Ring.SelectRechart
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



theorem SolvedTube.select_from [CompleteSpace E]
    (low : SolvedTube fourthOrder 8 ε x W δ τ v ψ)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (ha : 5 ≤ s) (hu : LocalMotion hs 8 p u) (hφ : ContDiffAt ℝ ∞ φ p)
    (hbase : branchMetric hs 8 0 (φ p) = sourceLimit ε (W x)) :
    ∀ᶠ y in 𝓝 (p,x), SourceLaw (δ y.2) ε (τ y.2) (W y.2)
      (branchMetric hs 8 (u y.1) (φ y.1)) →
      branchMetric hs 8 (u y.1) (φ y.1) = branchMetric fourthOrder 8 (v y.2) (ψ y.2) := by
  have h34 : (3:ℝ) ≤ 4 := by norm_num
  let w := fun y => lowerMotion fourthOrder thirdOrder h34 (v y)
  let b := fun y => lowerArray fourthOrder h34 (ψ y)
  have hb : ContinuousAt b x :=
    (lowerArray fourthOrder h34).continuous.continuousAt.comp low.smooth.continuousAt
  have ha₀ : branchMetric thirdOrder 8 0 (b x) = sourceLimit ε (W x) := by
    simpa only [map_zero] using (lowerArray_metric fourthOrder h34 0 (ψ x)).trans low.limit
  have hB : ∀ᶠ y in 𝓝 x, SourceLaw (δ y) ε (τ y) (W y)
      (branchMetric thirdOrder 8 (w y) (b y)) := by
    filter_upwards [low.law] with y hy
    unfold w b
    rw [lowerArray_metric]
    exact hy
  have hg := lower_geometry he low.baseline low.geometry
  have h := select_field (by norm_num) he hd h0 hl ⟨3,by norm_num⟩ low.baseline
    (low.motion.lower thirdOrder h34) (low.labels.lower thirdOrder h34) hg hb ha₀ hB
  have heq : branchMetric hs 8 0 (φ p) = branchMetric thirdOrder 8 (w x) (b x) := by
    unfold w
    rw [low.motion.2.1,map_zero,ha₀,hbase]
  filter_upwards [select_rechart ha hu low.motion hφ h heq] with y hy
  exact fun h' => (hy h').trans (lowerArray_metric fourthOrder h34 _ _)

end Dust.Spectral.Spatial
