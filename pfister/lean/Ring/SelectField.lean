import Ring.SolvedTube
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {r t : ℝ} {hs : 3/2 < s-1} {ht : 3/2 < t-1}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ τ : E → ℝ}
  {a : SourceArray hs r}

def SelectsField (hs : 3/2 < s-1) (r : ℝ) (x : E) (u : E → Motion hs)
    (B : E → Metric) (L : E → Metric → Prop) : Prop :=
  ∀ d : SourceArray hs r, branchMetric hs r 0 d = B x →
    ∀ᶠ y in 𝓝 (x,d), L y.1 (branchMetric hs r (u y.1) y.2) →
      branchMetric hs r (u y.1) y.2 = B y.1

theorem select_field [CompleteSpace E] (hr : 8 ≤ r)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hn : ∃ n : ℕ, s = n) {ψ : E → SourceArray hs r}
    (hy : BaselineChart (W x)) (hmot : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hg : LabelGeometry hs r x ε W) (hp : ContinuousAt ψ x)
    (hlim : branchMetric hs r 0 (ψ x) = sourceLimit ε (W x))
    (hlaw : ∀ᶠ y in 𝓝 x, SourceLaw (δ y) ε (τ y) (W y) (branchMetric hs r (u y) (ψ y))) :
    SelectsField hs r x u (fun y => branchMetric hs r (u y) (ψ y))
      (fun y => SourceLaw (δ y) ε (τ y) (W y)) := by
  intro d hd'
  dsimp only at hd'
  rw [hmot.2.1] at hd'
  have hm := trial_tube_patch hr he hy hmot hw hd h0 hl
    (meridian_trace_integer hn he hy) hg d
  obtain ⟨φ,_,_,hu⟩ := field_unique (by linarith) hmot hd h0 he hy (hd'.trans hlim) hm
  let k := fun y => ψ y - ψ x + d
  have hk : Tendsto k (𝓝 x) (𝓝 d) := by
    simpa only [sub_self,zero_add] using (hp.tendsto.sub
      (tendsto_const_nhds (x:=ψ x))).add (tendsto_const_nhds (x:=d))
  have ht : Tendsto (fun y => (y,k y)) (𝓝 x) (𝓝 (x,d)) := tendsto_id.prodMk_nhds hk
  filter_upwards [hu,continuousAt_fst.eventually (ht.eventually hu),
    continuousAt_fst.eventually hlaw] with y hy hc hb
  intro hB
  have heq : branchMetric hs r (u y.1) (k y.1) = branchMetric hs r (u y.1) (ψ y.1) := by
    funext z i j
    simp only [branchMetric,k,Pi.add_apply,Pi.sub_apply,map_add,map_sub,branch_amplitude hd',sub_add_cancel]
  change _ ↔ branchMetric hs r (u y.1) (k y.1) = _ at hc
  rw [heq] at hc
  exact (hy.mp hB).trans (hc.mp hb).symm

end Dust.Spectral.Spatial
