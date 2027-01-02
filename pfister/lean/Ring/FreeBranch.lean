import Ring.FreeAssembly
import Ring.FreeLabel
import Ring.FreeUnique
import Ring.SolvedTube
import Ring.TurnGeometry
import Ring.TubeLiftCertificate
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {Y : XY → XY}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {h : 1 < s} {V : E → DiskVector h}
variable {r : ℝ} {δ τ : E → ℝ}

variable {bb : 1 < s-1} {Q : E → FreeArgs bb}

structure FreeBranch (hs : 3/2 < s-1) (r ε : ℝ) (x : E) (W : E → XY → XY)
    (δ τ : E → ℝ) (v : E → Motion hs) (φ : E → SourceArray hs r) (bb : 1 < s-1) (Q : E → FreeArgs bb) : Prop where
  baseline : BaselineChart (W x)
  motion : LocalMotion hs r x v
  labels : TubeLabels hs x v ε W
  geometry : LabelGeometry hs r x ε W
  limit : branchMetric hs r 0 (φ x) = sourceLimit ε (W x)
  smooth : ContDiffAt ℝ ∞ φ x
  base : ∀ H, freeSource bb 0 ε (τ x) (W x) (Q x) H = sourceLimit ε (W x)
  law : ∀ᶠ y in 𝓝 x, FreeLaw bb (δ y) ε (τ y) (W y) (Q y) (branchMetric hs r (v y) (φ y))

theorem free_origin {U : XY → XY} {q : FreeArgs bb} (hq : FreeTrace bb U 0 q) :
    EqOn U (freePosition bb q) (closedRegion 2) := by
  intro p hp
  have h := hq.1 p hp
  rw [add_zero] at h
  exact (add_left_cancel h).symm

theorem solve_free_turn [CompleteSpace E] (hr : 8 ≤ r) (hs : 3/2 < s-1) (hs' : 1 < s-2)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hq : ContDiffAt ℝ ∞ Q x) (htq : FreeTrace bb Y 0 (Q x))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (ht : ContDiffAt ℝ ∞ τ x) (hp : 0 < τ x) :
    ∃ v φ, FreeBranch hs r ε x (turnChart (show 1 < s by linarith) Y x
      (fun y => (diskArgs bb (Q y).1).1)) δ τ v φ bb Q := by
  let h : 1 < s := by linarith
  let V := fun y => (diskArgs bb (Q y).1).1
  have hv : ContDiffAt ℝ ∞ V x := by
    have h' : ContDiffAt ℝ ∞ (fun y => diskArgs bb (Q y).1) x := hq.fst
    exact h'.fst
  have ha := free_origin htq
  let W := turnChart h Y x V
  have hb : BaselineChart (W x) := by rw [show W x = Y from turn_origin Y x V]; exact hy
  have hw : ∀ᶠ y in 𝓝 x, ∀ p, 3 < rad p → W y p = 0 := Eventually.of_forall (turn_outer Y x V hy)
  obtain ⟨A,hA,hval⟩ := turn_motion (by linarith) hn he hy hv
  have hval' : ∀ᶠ y in 𝓝 x, ∀ i (p : Domain),
      sobolevEmbed (show 3/2 < s by linarith) (A y i) p =
        (variation ε (W y - W x) (revolve ε (undo (W x)) p.ofLp) i : ℂ) := by
    rw [show W x = Y from turn_origin Y x V]
    exact Eventually.of_forall hval
  obtain ⟨v,hm,hv'⟩ := tube_motion hs he hr hb hw hA hval'
  have hl := tube_descent he hb hm hw hv'
  have hg := turn_geometry (by linarith : 4 ≤ r) hs hs' hn he hy hv ha
  obtain ⟨a,ha'⟩ := baseline_array_at hs he hb (by linarith : 4 ≤ r)
  have ht' := (ht.div_const ε).sqrt (div_pos hp he.1).ne'
  have hbase : ∀ H, freeSource bb 0 ε (τ x) (W x) (Q x) H = sourceLimit ε (W x) := by
    intro H
    rw [show W x = Y from turn_origin Y x V,
      free_source_eq he (chart_ok hy) (chart_ok hy) (fun _ _ => rfl) htq ha
        (by norm_num [rad] : rad (0:XY) ≤ 1/2), einsteinSource_zero he hy]
  obtain ⟨h₁,h₂,h₃⟩ := free_label hr hs hn he hb hq
  have hpatch := free_trial_tube_patch hr he hb hm hl hd h0 ht'
    (meridian_trace_integer hn he hb) hg h₁ h₂ h₃ a
  obtain ⟨φ,hφ,hφd,huniq⟩ := free_field_unique (by linarith) hm hd h0 hbase ha' hpatch
  have hρ : Tendsto (fun y => (y,φ y)) (𝓝 x) (𝓝 (x,a)) := by
    rw [← hφ]
    exact tendsto_id.prodMk_nhds hφd.continuousAt
  refine ⟨v,φ,hb,hm,hl,hg,by rw [hφ,ha'],hφd,hbase,?_⟩
  filter_upwards [hρ.eventually huniq] with y hy'
  exact hy'.mpr rfl

end Dust.Spectral.Spatial
