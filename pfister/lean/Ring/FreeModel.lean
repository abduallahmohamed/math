import Ring.NearBranchKick
import Ring.FreeGraphDerivative
import Ring.FreeCompareKick
import Ring.FreeTranslated
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {s ε : ℝ} {Y : XY → XY}
abbrev FreeState (bb : 1 < s-1) := ℝ × FreeArgs bb × ℝ

def freeState (bb : 1 < s-1) (y : ℝ × StateAt (show 1 < s by linarith)) : FreeState bb :=
  (y.1,graphInput bb y.2.1,y.2.2)

theorem freeState_smooth (bb : 1 < s-1) : ContDiff ℝ ∞ (freeState bb) :=
  contDiff_fst.prodMk (((graphInput_smooth bb).comp contDiff_snd.fst).prodMk contDiff_snd.snd)

structure FreeModel (hs : 3/2 < s-1) (bb : 1 < s-1) (ε : ℝ) (Y : XY → XY)
    (z : StateAt (show 1 < s by linarith)) (W : FreeState bb → XY → XY)
    (v : FreeState bb → Motion hs) (φ : FreeState bb → SourceArray hs 8)
    (K : FreeState bb → DiskVector (show 1 < s by linarith)) : Prop where
  origin : W (freeState bb (0,z)) = Y
  graph : ∀ y, W (freeState bb y) = stateChart (show 1 < s by linarith) Y z y
  agree : ∀ y, EqOn (W y) (freePosition bb y.2.1) (closedRegion 2)
  branch : FreeBranch hs 8 ε (freeState bb (0,z)) W Prod.fst (fun y => y.2.2) v φ bb (fun y => y.2.1)
  smooth : ∀ᶠ y in 𝓝 (freeState bb (0,z)), ContDiffAt ℝ ∞ K y
  kick : ∀ᶠ y in 𝓝 (freeState bb (0,z)), EqOn (vectorValue (show 1 < s by linarith) (K y))
    (independentKick y.1 ε y.2.2 (W y) (freeVelocity bb y.2.1)
      (physicalBranch hs 8 (v y) (φ y))) (closedRegion 2)

theorem free_model (hs : 3/2 < s-1) (bb : 1 < s-1) (hs' : 1 < s-2)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    {h : 1 < s} {z : StateAt h} (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2))
    (hp : 0 < z.2) : ∃ W v φ K, FreeModel hs bb ε Y z W v φ K := by
  let x := freeState bb (0,z)
  let Q := fun y : FreeState bb => y.2.1
  let τ := fun y : FreeState bb => y.2.2
  have htq : FreeTrace bb Y 0 (Q x) :=
    graphInput_trace bb hs' z.1 (contDiff_id.add (hy.smooth.of_le (by simp))) ha
  have hq : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Q y := Eventually.of_forall fun _ => contDiffAt_snd.fst
  have ht : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ τ y := Eventually.of_forall fun _ => contDiffAt_snd.snd
  have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Prod.fst y := Eventually.of_forall fun _ => contDiffAt_fst
  obtain ⟨v,φ,b,hv,hφ⟩ := near_solve_free_turn (r := 8) le_rfl hs hs' hn he hy hq htq hd rfl ht hp
  have hl : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) y := by
    filter_upwards [ht,ht.self_of_nhds.continuousAt.eventually (lt_mem_nhds (show 0 < τ x from hp))]
      with y hy' hpos
    exact (hy'.div_const ε).sqrt (div_pos hpos he.1).ne'
  let V := fun y => (diskArgs bb (Q y).1).1
  have hw (y) : EqOn (turnChart h Y x V y) (freePosition bb (Q y)) (closedRegion 2) :=
    turn_agree (V := V) (free_origin htq) y
  obtain ⟨K,hK,heq⟩ := b.near_kick (h := h) le_rfl hn he hv hφ hq hd rfl hl (Eventually.of_forall hw)
  exact ⟨turnChart h Y x V,v,φ,K,⟨turn_origin Y x V,fun _ => rfl,hw,b,hK,heq⟩⟩

end Dust.Spectral.Spatial
