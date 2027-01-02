import Ring.FreeModel

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {s ε : ℝ} {Y : XY → XY} {hs : 3/2 < s-1} {ba : 1 < s-1}
    {k : 1 < s} {j : (1:ℝ) < 4} {z : StateAt k} {w : StateAt j}
    {W : FreeState ba → XY → XY} {u : FreeState ba → Motion hs}
    {φ : FreeState ba → SourceArray hs 8} {K : FreeState ba → DiskVector k}
    {v : ℝ × StateAt j → Motion fourthOrder} {ψ : ℝ × StateAt j → SourceArray fourthOrder 8}

theorem FreeModel.read_joint (high : FreeModel hs ba ε Y z W u φ K)
    (low : SolvedTube fourthOrder 8 ε ((0:ℝ),w) (stateChart j Y w)
      Prod.fst (fun y => y.2.2) v ψ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hp : 0 < w.2) (ha : 5 ≤ s) :
    ∀ᶠ y in 𝓝 (freeState ba (0,z),((0:ℝ),w)), y.1.1 = y.2.1 → y.1.2.2 = y.2.2.2 →
      ∀ (U : XY → XY) (p : XY), rad p ≤ 1/2 →
        EqOn U (stateChart j Y w y.2) (closedRegion 2) → FreeTrace ba U p y.1.2.1 →
        ∀ a, rad a < 2 → rad (a+p) < 2 →
          vectorValue k (K y.1) a =
            kickForce y.2.1 ε y.2.2.2 (stateChart j Y w y.2)
              (physicalBranch fourthOrder 8 (v y.2) (ψ y.2)) 0 (a+p) := by
  have hbase : W (freeState ba (0,z)) = stateChart j Y w (0,w) :=
    high.origin.trans (turn_origin Y ((0:ℝ),w) (fun y : ℝ × StateAt j => positionPart j y.2)).symm
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt j => Real.sqrt (y.2.2 / ε)) (0,w) :=
    (contDiffAt_snd.snd.div_const ε).sqrt (div_pos hp he.1).ne'
  have hf : Tendsto Prod.fst (𝓝 (freeState ba (0,z),((0:ℝ),w)))
      (𝓝 (freeState ba (0,z))) := continuousAt_fst
  filter_upwards [high.branch.translated_field low he contDiffAt_fst rfl hl ha hbase
    (Eventually.of_forall high.agree),hf.eventually high.kick] with y ht hk
  intro hδ hτ U p hp' hu hq a hx hx'
  exact (hk ((arc_disk (by norm_num)).mpr hx.le)).trans
    ((ht hδ hτ U p hp' hu hq).2 a hx hx')

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.FreeModel.read_joint
