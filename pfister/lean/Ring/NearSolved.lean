import Ring.NearTrial
import Ring.FreeBranch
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

theorem near_solve_free_turn [CompleteSpace E] (hr : 8 ≤ r) (hs : 3/2 < s-1) (hs' : 1 < s-2)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hq : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ Q z) (htq : FreeTrace bb Y 0 (Q x))
    (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (ht : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ τ z) (hp : 0 < τ x) :
    ∃ v φ, FreeBranch hs r ε x (turnChart (show 1 < s by linarith) Y x
      (fun y => (diskArgs bb (Q y).1).1)) δ τ v φ bb Q ∧
        (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ v z) ∧ (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ φ z) := by
  let h : 1 < s := by linarith
  let V := fun y => (diskArgs bb (Q y).1).1
  have hv : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ V z := by
    filter_upwards [hq] with z hz
    have h' : ContDiffAt ℝ ∞ (fun y => diskArgs bb (Q y).1) z := hz.fst
    exact h'.fst
  have ha := free_origin htq
  let W := turnChart h Y x V
  have hb : BaselineChart (W x) := by rw [show W x = Y from turn_origin Y x V]; exact hy
  have hw : ∀ᶠ y in 𝓝 x, ∀ p, 3 < rad p → W y p = 0 := Eventually.of_forall (turn_outer Y x V hy)
  obtain ⟨A,hA,hval⟩ := near_turn_motion (by linarith) hn he hy hv
  have hval' : ∀ᶠ y in 𝓝 x, ∀ i (p : Domain),
      sobolevEmbed (show 3/2 < s by linarith) (A y i) p =
        (variation ε (W y - W x) (revolve ε (undo (W x)) p.ofLp) i : ℂ) := by
    rw [show W x = Y from turn_origin Y x V]
    exact Eventually.of_forall hval
  obtain ⟨v,hm,hdv,hv'⟩ := near_tube_motion hs he hr hb hw hA hval'
  have hl := tube_descent he hb hm hw hv'
  have hg := turn_geometry (by linarith : 4 ≤ r) hs hs' hn he hy hv.self_of_nhds ha
  obtain ⟨a,ha'⟩ := baseline_array_at hs he hb (by linarith : 4 ≤ r)
  have ht' : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) z := by
    filter_upwards [ht,ht.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp)] with z hz hpos
    exact (hz.div_const ε).sqrt (div_pos hpos he.1).ne'
  have hbase : ∀ H, freeSource bb 0 ε (τ x) (W x) (Q x) H = sourceLimit ε (W x) := by
    intro H
    rw [show W x = Y from turn_origin Y x V,
      free_source_eq he (chart_ok hy) (chart_ok hy) (fun _ _ => rfl) htq ha
        (by norm_num [rad] : rad (0:XY) ≤ 1/2), einsteinSource_zero he hy]
  obtain ⟨h₁,h₂,h₃⟩ := near_free_label hr hs hn he hb hq
  obtain ⟨hR,hJ⟩ := near_turn_geometry (by linarith : 4 ≤ r) hs hs' hn he hy hv ha
  have hpatch := near_trial_rhs hr he hb hm hl hdv hd h0 ht'
    (meridian_trace_integer hn he hb) hR hJ h₁ h₂ h₃ a
  obtain ⟨φ,hφ,hφd,hsrc⟩ := free_near_solution hm.2.1 h0 hbase ha' hpatch
  exact ⟨v,φ,⟨hb,hm,hl,hg,by rw [hφ,ha'],hφd.self_of_nhds,hbase,hsrc⟩,hdv,hφd⟩

end Dust.Spectral.Spatial
