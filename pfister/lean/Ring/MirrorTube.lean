import Ring.MirrorBranchField
import Ring.MirrorExtension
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
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

theorem SolvedTube.mirror [CompleteSpace E] {φ : E → SourceArray hs 8}
    (h : SolvedTube hs 8 ε x W δ τ u φ) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hn : ∃ n : ℕ, s = n)
    (hmw : ∀ᶠ y in 𝓝 x, ChartMirror (W y)) (hcd : ∀ᶠ y in 𝓝 x, ContDiff ℝ 1 (W y)) :
    ∀ᶠ y in 𝓝 x, FieldMirror (branchMetric hs 8 (u y) (φ y)) ∧
      FieldMirror (physicalBranch hs 8 (u y) (φ y)) := by
  have hm := trial_tube_patch le_rfl he h.baseline h.motion h.labels hd h0 hl
    (meridian_trace_integer hn he h.baseline) h.geometry (φ x)
  have H := field_mirror (by norm_num) h.motion h.labels hd h0 he h.baseline h.limit hmw hcd hm
  have ht : Tendsto (fun y => (y,φ y)) (𝓝 x) (𝓝 (x,φ x)) :=
    tendsto_id.prodMk_nhds h.smooth.continuousAt
  have hv : Tendsto u (𝓝 x) (𝓝 0) := h.motion.2.1 ▸ h.motion.1.continuousAt.tendsto
  filter_upwards [h.law,ht.eventually H,hv.eventually (branch_decay_local hs 8)] with y hy hm' hb
  obtain ⟨C,hc,hB⟩ := hb (φ y)
  exact ⟨hm' hy,mirror_poisson hc hB (hm' hy)⟩

theorem SolvedTube.state_mirror {k : 1 < s} {z : StateAt k}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hm : ChartMirror Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), FieldMirror (physicalBranch hs 8 (v y) (φ y)) := by
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt k => y.2.2) (0,z) := contDiffAt_snd.snd
  have hd (y : ℝ × StateAt k) : ContDiff ℝ 1 (stateChart k Y z y) := by
    have hc : ContDiff ℝ 1 (deform (stateChart k Y z y)) := turn_c1 ha hy _ _ y
    simpa only [deform,id_eq,add_sub_cancel_left] using hc.sub contDiff_id
  exact (h.mirror he contDiffAt_fst rfl ((hl.div_const ε).sqrt (div_pos hp he.1).ne') hn
    (Eventually.of_forall (stateChart_flip hm z)) (Eventually.of_forall hd)).mono fun _ H => H.2

end Dust.Spectral.Spatial
