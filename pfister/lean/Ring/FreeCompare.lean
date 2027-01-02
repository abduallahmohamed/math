import Ring.FreeBranch
import Ring.FreeSelect
import Ring.FreeLowerLaw

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {s ε : ℝ} {hs : 3/2 < s-1}
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : E} {p : P} {W : E → XY → XY} {Z : P → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion fourthOrder} {u : P → Motion hs}
    {ψ : E → SourceArray fourthOrder 8} {φ : P → SourceArray hs 8}
    {bb : 1 < (4:ℝ)-1} {Q : E → FreeArgs bb}
    {ba : 1 < s-1} {A : P → FreeArgs ba} {σ t : P → ℝ}

theorem FreeBranch.select_from
    (low : FreeBranch fourthOrder 8 ε x W δ τ v ψ bb Q)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hq : ContDiffAt ℝ ∞ Q x)
    (ha : 5 ≤ s) (hu : LocalMotion hs 8 p u) (hφ : ContDiffAt ℝ ∞ φ p)
    (hbase : branchMetric hs 8 0 (φ p) = sourceLimit ε (W x)) :
    ∀ᶠ y in 𝓝 (p,x), FreeLaw bb (δ y.2) ε (τ y.2) (W y.2) (Q y.2)
      (branchMetric hs 8 (u y.1) (φ y.1)) →
      branchMetric hs 8 (u y.1) (φ y.1) = branchMetric fourthOrder 8 (v y.2) (ψ y.2) := by
  obtain ⟨h₁,h₂,h₃⟩ := free_label (r := 8) le_rfl fourthOrder ⟨4,by norm_num⟩ he low.baseline hq
  exact free_select_from (bb := bb) (Q := Q) he hd h0 hl low.baseline low.motion low.labels
    low.geometry h₁ h₂ h₃ low.base low.smooth.continuousAt low.limit low.law ha hu hφ hbase

/-- Near their common base field the two free branches agree whenever the
physical parameters agree and the higher-order input restricts to the lower one. -/
theorem FreeBranch.compatible
    (low : FreeBranch fourthOrder 8 ε x W δ τ v ψ bb Q)
    (high : FreeBranch hs 8 ε p Z σ t u φ ba A)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hq : ContDiffAt ℝ ∞ Q x)
    (ha : 5 ≤ s) (hbase : sourceLimit ε (Z p) = sourceLimit ε (W x))
    (hZ : ∀ᶠ y in 𝓝 p, EqOn (Z y) (freePosition ba (A y)) (closedRegion 2))
    (hW : ∀ᶠ y in 𝓝 x, EqOn (W y) (freePosition bb (Q y)) (closedRegion 2)) :
    ∀ᶠ y in 𝓝 (p,x), σ y.1 = δ y.2 → t y.1 = τ y.2 →
      freeLower ba bb (by linarith) (A y.1) = Q y.2 →
      branchMetric hs 8 (u y.1) (φ y.1) = branchMetric fourthOrder 8 (v y.2) (ψ y.2) := by
  have tf : Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
  have ts : Tendsto Prod.snd (𝓝 (p,x)) (𝓝 x) := continuousAt_snd
  have hsel := low.select_from he hd h0 hl hq ha high.motion high.smooth (high.limit.trans hbase)
  filter_upwards [hsel,tf.eventually high.law,tf.eventually high.labels,
    ts.eventually low.labels,tf.eventually hZ,ts.eventually hW] with y hy hb hz hw h₁ h₂
  intro hδ ht hq'
  apply hy
  rw [← hq',← hδ,← ht]
  rw [← hq'] at h₂
  exact (free_lower_law ba bb (by linarith) (A y.1)
    ⟨hz.1,hz.2.1⟩ ⟨hw.1,hw.2.1⟩ h₁ h₂ _ _ _ _).mp hb

omit [CompleteSpace E] in
/-- Matching the base data already gives the required common limit, even if
the two charts differ off the disk. -/
theorem FreeBranch.compatible_limit
    (low : FreeBranch fourthOrder 8 ε x W δ τ v ψ bb Q)
    (high : FreeBranch hs 8 ε p Z σ t u φ ba A)
    (h : 4 ≤ s) (ht : t p = τ x) (hq : freeLower ba bb h (A p) = Q x)
    (hZ : EqOn (Z p) (freePosition ba (A p)) (closedRegion 2))
    (hW : EqOn (W x) (freePosition bb (Q x)) (closedRegion 2)) :
    sourceLimit ε (Z p) = sourceLimit ε (W x) := by
  rw [← hq] at hW
  let B := sourceLimit ε (Z p)
  have hlaw : FreeLaw ba 0 ε (t p) (Z p) (A p) B := (high.base (poissonMetric B)).symm
  have heq := (free_lower_law ba bb h (A p) (chart_ok high.baseline) (chart_ok low.baseline)
    hZ hW 0 ε (t p) B).mp hlaw
  rw [ht,hq] at heq
  exact Eq.trans heq (low.base (poissonMetric B))

end Dust.Spectral.Spatial
