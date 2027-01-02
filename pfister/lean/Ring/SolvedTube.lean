import Ring.TurnMotion
import Ring.TurnGeometry
import Ring.TubeLiftCertificate
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {h : 1 < s} {V : E → DiskVector h}
variable {r : ℝ} {δ τ : E → ℝ}

structure SolvedTube (hs : 3/2 < s-1) (r ε : ℝ) (x : E) (W : E → XY → XY)
    (δ τ : E → ℝ) (v : E → Motion hs) (φ : E → SourceArray hs r) : Prop where
  baseline : BaselineChart (W x)
  motion : LocalMotion hs r x v
  labels : TubeLabels hs x v ε W
  geometry : LabelGeometry hs r x ε W
  limit : branchMetric hs r 0 (φ x) = sourceLimit ε (W x)
  smooth : ContDiffAt ℝ ∞ φ x
  law : ∀ᶠ y in 𝓝 x, SourceLaw (δ y) ε (τ y) (W y) (branchMetric hs r (v y) (φ y))
  classical : ∀ᶠ y in 𝓝 x, ClassicalSource (branchMetric hs r (v y) (φ y))
  value : ∀ i j, DiskFamily (show 1 < s by linarith) x (fun y q =>
    onRing ε (W y) (physicalBranch hs r (v y) (φ y)) q i j)
  jet : ∀ a i j, DiskFamily (show 1 < s by linarith) x (fun y q =>
    partialD a (fun p => physicalBranch hs r (v y) (φ y) p i j) (atMeridian ε (W y) q))

theorem solve_turn [CompleteSpace E] (hr : 8 ≤ r) (hs : 3/2 < s-1) (hs' : 1 < s-2)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hv : ContDiffAt ℝ ∞ V x) (ha : EqOn Y (vectorValue h (V x)) (closedRegion 2))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (ht : ContDiffAt ℝ ∞ τ x) (hp : 0 < τ x) :
    ∃ v φ, SolvedTube hs r ε x (turnChart h Y x V) δ τ v φ := by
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
  obtain ⟨φ,hφ,hφd,hsrc⟩ := tube_field_solution hr he hb hm hl hd h0 ht'
    (meridian_trace_integer hn he hb) hg ha'
  have hc := tube_classical hr he hb hm hl hd h0 ht' hn hg ha' hφ hφd.continuousAt hsrc
  exact ⟨v,φ,hb,hm,hl,hg,by rw [hφ,ha'],hφd,hsrc,hc,
    fun i j => (onRing_full_order (by linarith) he hb hm hl hφd hc i j).disk (by linarith) hn he hb,
    fun k i j => (onRing_jet_full_order (by linarith) he hb hm hl hφd hc k i j).disk (by linarith) hn he hb⟩

end Dust.Spectral.Spatial
