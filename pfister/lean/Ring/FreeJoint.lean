import Ring.FreeModel
import Ring.StateProjection
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {Y : XY → XY} {hs : 3/2 < s-1} {bb : 1 < s-1} {k : 1 < s}
    {z : StateAt k}
    {W : FreeState bb → XY → XY} {v : FreeState bb → Motion hs}
    {φ : FreeState bb → SourceArray hs 8} {K : FreeState bb → DiskVector k}

def freeSlice (bb : 1 < s-1) (K : FreeState bb → DiskVector k) (y : ℝ × StateAt k) (q : FreeArgs bb) :
    DiskVector k := K (y.1,q,y.2.2)

theorem FreeModel.slice_smooth (m : FreeModel hs bb ε Y z W v φ K) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ContDiffAt ℝ ∞ (freeSlice bb K y) (graphInput bb y.2.1) := by
  have ht := (freeState_smooth bb).continuous.tendsto ((0:ℝ),z)
  filter_upwards [ht.eventually m.smooth] with y hy
  exact hy.comp (f := fun q => (y.1,q,y.2.2)) _ (contDiffAt_const.prodMk
    (contDiffAt_id.prodMk contDiffAt_const))

variable {bc : 1 < (4:ℝ)-1} {l : 1 < (4:ℝ)}

variable {Z : FreeState bc → XY → XY} {u : FreeState bc → Motion fourthOrder}
    {ψ : FreeState bc → SourceArray fourthOrder 8} {L : FreeState bc → DiskVector l}

theorem FreeModel.joint (ha : 5 ≤ s) {w : StateAt l}
    (m : FreeModel hs bb ε Y z W v φ K)
    (n : FreeModel fourthOrder bc ε Y w Z u ψ L)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hp : 0 < w.2) :
    ∀ᶠ y in 𝓝 (freeState bb (0,z),freeState bc (0,w)),
      y.1.1 = y.2.1 → y.1.2.2 = y.2.2.2 → freeLower bb bc (by linarith) y.1.2.1 = y.2.2.1 →
      L y.2 = lowerVector k l (by linarith) (K y.1) := by
  let x := freeState bc (0,w)
  have hl : ContDiffAt ℝ ∞ (fun y : FreeState bc => Real.sqrt (y.2.2 / ε)) x :=
    (contDiffAt_snd.snd.div_const ε).sqrt (div_pos hp he.1).ne'
  have hbase := congrArg (sourceLimit ε) (m.origin.trans n.origin.symm)
  exact n.branch.compatible_kick m.branch he contDiffAt_fst rfl hl contDiffAt_snd.fst ha
    hbase (Eventually.of_forall m.agree) (Eventually.of_forall n.agree) m.kick n.kick

end Dust.Spectral.Spatial
