import Ring.FreeSourceShift
import Ring.TurnDisk

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {s r ε : ℝ} {Y : XY → XY}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem free_label {bb : 1 < s-1} {Q : E → FreeArgs bb}
    (hr : 8 ≤ r) (hs : 3/2 < s-1) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hq : ContDiffAt ℝ ∞ Q x) :
    LabelPatch hs r x ε Y (fun y p => (freeVelocity bb (Q y) p).1) ∧
    LabelPatch hs r x ε Y (fun y p => (freeVelocity bb (Q y) p).2) ∧
    LabelPatch hs r x ε Y (fun y => freeWeight bb (Q y)) := by
  have hn' : ∃ n : ℕ, s-1 = n := by
    obtain ⟨n,rfl⟩ := hn
    cases n with
    | zero => norm_num at hs
    | succ n => exact ⟨n,by push_cast; ring⟩
  have ha : 1 < s := by linarith
  have vel {V : E → DiskH ha} (hv : ContDiffAt ℝ ∞ V x) :
      LabelPatch hs r x ε Y (fun y => diskValue ha (V y)) := by
    let L := lowerDisk ha bb (by linarith)
    apply DiskFamily.patch hs _ (by linarith) hn' he hy
    exact ⟨L ∘ V,L.contDiff.contDiffAt.comp x hv,Eventually.of_forall
      fun y _ hp => lowerDisk_value ha bb (by linarith) (V y) hp⟩
  refine ⟨vel hq.snd.fst,vel hq.snd.snd,?_⟩
  let W := fun y => (diskArgs bb (Q y).1).2
  have hw : ContDiffAt ℝ ∞ W x := by
    have h : ContDiffAt ℝ ∞ (fun y => diskArgs bb (Q y).1) x := hq.fst
    exact h.snd
  let L := (restrictH bb).comp
    ((realPlane bb).subtypeL.comp (vanish bb (closedRegion (3/2))ᶜ).subtypeL)
  apply DiskFamily.patch hs _ (by linarith) hn' he hy
  exact ⟨L ∘ W,L.contDiff.contDiffAt.comp x hw,Eventually.of_forall
    fun y _ hp => restrict_value bb (W y).val.property hp⟩

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.free_label
