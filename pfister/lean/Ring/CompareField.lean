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

theorem compare_field [CompleteSpace E] (hr : 8 ≤ r)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hn : ∃ n : ℕ, s = n) (hg : LabelGeometry hs r x ε W)
    (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
    {P : Type} [TopologicalSpace P] {p : P} {ι : P → E} (hi : Tendsto ι (𝓝 p) (𝓝 x))
    {b c : P → SourceArray hs r} {d : SourceArray hs r}
    (hb : Tendsto b (𝓝 p) (𝓝 a)) (hc : Tendsto c (𝓝 p) (𝓝 d))
    (hd' : branchMetric hs r 0 d = sourceLimit ε (W x))
    (hB : ∀ᶠ q in 𝓝 p, SourceLaw (δ (ι q)) ε (τ (ι q)) (W (ι q))
      (branchMetric hs r (u (ι q)) (b q)))
    (hC : ∀ᶠ q in 𝓝 p, SourceLaw (δ (ι q)) ε (τ (ι q)) (W (ι q))
      (branchMetric hs r (u (ι q)) (c q))) :
    ∀ᶠ q in 𝓝 p, branchMetric hs r (u (ι q)) (b q) = branchMetric hs r (u (ι q)) (c q) := by
  have hm := trial_tube_patch hr he hy hu hw hd h0 hl (meridian_trace_integer hn he hy) hg a
  obtain ⟨φ,_,_,huniq⟩ := field_unique (by linarith) hu hd h0 he hy ha hm
  let k := fun q => c q - d + a
  have hk : Tendsto k (𝓝 p) (𝓝 a) := by
    simpa only [sub_self,zero_add] using (hc.sub (tendsto_const_nhds (x := d))).add
      (tendsto_const_nhds (x := a))
  have hA := branch_amplitude (ha.trans hd'.symm)
  filter_upwards [(hi.prodMk_nhds hb).eventually huniq,(hi.prodMk_nhds hk).eventually huniq,
    hB,hC] with q hq hq' h1 h2
  have heq : branchMetric hs r (u (ι q)) (k q) = branchMetric hs r (u (ι q)) (c q) := by
    funext y i j
    simp only [branchMetric,k,Pi.add_apply,Pi.sub_apply,map_add,map_sub,hA,sub_add_cancel]
  rw [← heq] at h2 ⊢
  exact (hq.mp h1).trans (hq'.mp h2).symm

end Dust.Spectral.Spatial
