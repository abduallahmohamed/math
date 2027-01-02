import Ring.FreeUnique
import Ring.FreeAssembly
import Ring.SelectRechart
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

variable {d : ℝ} {bb : 1 < d-1} {Q : E → FreeArgs bb}

theorem free_select_field [CompleteSpace E] (hr : 8 ≤ r)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hn : ∃ n : ℕ, s = n) {ψ : E → SourceArray hs r}
    (hy : BaselineChart (W x)) (hmot : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hg : LabelGeometry hs r x ε W)
    (hv₁ : LabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).1))
    (hv₂ : LabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).2))
    (hweight : LabelPatch hs r x ε (W x) (fun y => freeWeight bb (Q y)))
    (hbase : ∀ H, freeSource bb 0 ε (τ x) (W x) (Q x) H = sourceLimit ε (W x))
    (hp : ContinuousAt ψ x)
    (hlim : branchMetric hs r 0 (ψ x) = sourceLimit ε (W x))
    (hlaw : ∀ᶠ y in 𝓝 x, FreeLaw bb (δ y) ε (τ y) (W y) (Q y) (branchMetric hs r (u y) (ψ y))) :
    SelectsField hs r x u (fun y => branchMetric hs r (u y) (ψ y))
      (fun y => FreeLaw bb (δ y) ε (τ y) (W y) (Q y)) := by
  intro d hd'
  dsimp only at hd'
  rw [hmot.2.1] at hd'
  have hm := free_trial_tube_patch (bb := bb) (Q := Q) hr he hy hmot hw hd h0 hl
    (meridian_trace_integer hn he hy) hg hv₁ hv₂ hweight d
  obtain ⟨φ,_,_,hu⟩ := free_field_unique (by linarith) hmot hd h0 hbase (hd'.trans hlim) hm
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

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {v : E → Motion fourthOrder} {u : P → Motion hs}
    {ψ : E → SourceArray fourthOrder 8} {φ : P → SourceArray hs 8}

theorem free_select_from [CompleteSpace E]
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hy : BaselineChart (W x)) (hmot : LocalMotion fourthOrder 8 x v)
    (hw : TubeLabels fourthOrder x v ε W)
    (hg : LabelGeometry fourthOrder 8 x ε W)
    (hv₁ : LabelPatch fourthOrder 8 x ε (W x) (fun y p => (freeVelocity bb (Q y) p).1))
    (hv₂ : LabelPatch fourthOrder 8 x ε (W x) (fun y p => (freeVelocity bb (Q y) p).2))
    (hweight : LabelPatch fourthOrder 8 x ε (W x) (fun y => freeWeight bb (Q y)))
    (hbase : ∀ H, freeSource bb 0 ε (τ x) (W x) (Q x) H = sourceLimit ε (W x))
    (hp : ContinuousAt ψ x)
    (hlim : branchMetric fourthOrder 8 0 (ψ x) = sourceLimit ε (W x))
    (hlaw : ∀ᶠ y in 𝓝 x, FreeLaw bb (δ y) ε (τ y) (W y) (Q y)
      (branchMetric fourthOrder 8 (v y) (ψ y)))
    (ha : 5 ≤ s) (hu : LocalMotion hs 8 p u) (hφ : ContDiffAt ℝ ∞ φ p)
    (hlimHigh : branchMetric hs 8 0 (φ p) = sourceLimit ε (W x)) :
    ∀ᶠ y in 𝓝 (p,x), FreeLaw bb (δ y.2) ε (τ y.2) (W y.2) (Q y.2)
      (branchMetric hs 8 (u y.1) (φ y.1)) →
      branchMetric hs 8 (u y.1) (φ y.1) = branchMetric fourthOrder 8 (v y.2) (ψ y.2) := by
  have h34 : (3:ℝ) ≤ 4 := by norm_num
  let w := fun y => lowerMotion fourthOrder thirdOrder h34 (v y)
  let b := fun y => lowerArray fourthOrder h34 (ψ y)
  have hb : ContinuousAt b x :=
    (lowerArray fourthOrder h34).continuous.continuousAt.comp hp
  have ha₀ : branchMetric thirdOrder 8 0 (b x) = sourceLimit ε (W x) := by
    simpa only [map_zero] using (lowerArray_metric fourthOrder h34 0 (ψ x)).trans hlim
  have hB : ∀ᶠ y in 𝓝 x, FreeLaw bb (δ y) ε (τ y) (W y) (Q y)
      (branchMetric thirdOrder 8 (w y) (b y)) := by
    filter_upwards [hlaw] with y hy
    unfold w b
    rw [lowerArray_metric]
    exact hy
  have transfer {f : E → XY → ℝ} (h : LabelPatch fourthOrder 8 x ε (W x) f) :
      LabelPatch thirdOrder 8 x ε (W x) f := by
    have ht := h.disk (by norm_num) ⟨3,by norm_num⟩ he hy
    have hv := (ht.lower (by norm_num)).patch (r := 8) (by norm_num) (by norm_num) ⟨2,by norm_num⟩ he hy
    have aux {k : ℝ} (e : k = 3-1) {hk : 3/2 < k} (q : LabelPatch hk 8 x ε (W x) f) :
        LabelPatch thirdOrder 8 x ε (W x) f := by subst k; exact q
    exact aux (k := (4:ℝ)-1-1) (by norm_num) hv
  have h := free_select_field (bb := bb) (Q := Q) (by norm_num) he hd h0 hl ⟨3,by norm_num⟩ hy
    (hmot.lower thirdOrder h34) (hw.lower thirdOrder h34) (lower_geometry he hy hg)
    (transfer hv₁) (transfer hv₂) (transfer hweight) hbase hb ha₀ hB
  have heq : branchMetric hs 8 0 (φ p) = branchMetric thirdOrder 8 (w x) (b x) := by
    unfold w
    rw [hmot.2.1,map_zero,ha₀,hlimHigh]
  filter_upwards [select_rechart ha hu hmot hφ h heq] with y hy
  exact fun h' => (hy h').trans (lowerArray_metric fourthOrder h34 _ _)

end
end Dust.Spectral.Spatial
