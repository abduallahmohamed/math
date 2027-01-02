import Ring.NearSolved
import Ring.NearKick
import Ring.NearFullOrder
import Ring.FreeBranchKick
import Ring.FreeBranch
import Ring.FreeClassical
import Ring.FreeKickFamily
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

variable {hs : 3/2 < s-1} {W : E → XY → XY} {v : E → Motion hs} {φ : E → SourceArray hs r}

theorem FreeBranch.near_kick [CompleteSpace E] (b : FreeBranch hs r ε x W δ τ v φ bb Q)
    (hr : 8 ≤ r) (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hv : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ v z) (hφ : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ φ z)
    (hq : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ Q z) (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (hl : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) z)
    (hw : ∀ᶠ y in 𝓝 x, EqOn (W y) (freePosition bb (Q y)) (closedRegion 2)) :
    ∃ K : E → DiskVector h, (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ K z) ∧ ∀ᶠ y in 𝓝 x,
      EqOn (vectorValue h (K y)) (independentKick (δ y) ε (τ y) (W y) (freeVelocity bb (Q y))
        (physicalBranch hs r (v y) (φ y))) (closedRegion 2) := by
  have hc := b.classical hr hn he hq.self_of_nhds hd.self_of_nhds h0 hl.self_of_nhds
  have hx : ∀ᶠ z in 𝓝 x, DiskFamily h z (fun y p => (deform (W y) p).1) := by
    filter_upwards [hq,hw.eventually_nhds] with z hz hw
    have ha : ContDiffAt ℝ ∞ (fun y => diskArgs bb (Q y).1) z := hz.fst
    obtain ⟨a,ha'⟩ := smooth_disk h (contDiff_fst (E := ℝ) (F := ℝ))
    refine ⟨fun y => a + (diskArgs bb (Q y).1).1.1,contDiffAt_const.add ha.fst.fst,?_⟩
    filter_upwards [hw] with y hy
    intro p hp
    rw [deform,hy hp,Prod.fst_add,← ha' p hp]
    simp [freePosition,diskValue,vectorValue]
  apply near_free_kick_family (by linarith) hn he b.baseline hd h0 hl hx
  · filter_upwards [hq] with z hz
    exact ⟨⟨_,hz.snd.fst,Eventually.of_forall fun _ _ _ => rfl⟩,
      ⟨_,hz.snd.snd,Eventually.of_forall fun _ _ _ => rfl⟩⟩
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [near_onRing_full_order (by linarith) he b.baseline b.motion b.labels hv hφ hc i j]
      with z hz
    exact hz.disk (by linarith) hn he b.baseline
  refine eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [near_onRing_jet_full_order (by linarith) he b.baseline b.motion b.labels hv hφ hc k i j]
    with z hz
  exact hz.disk (by linarith) hn he b.baseline

end Dust.Spectral.Spatial
