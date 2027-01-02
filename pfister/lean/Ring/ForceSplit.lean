import Ring.LapProduct
import Ring.PositionPower
import Ring.WeightPower
import Ring.GravityAverage
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open ForceLevels
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {a b : ℝ}

abbrev FreeArgs (ba : 1 < a-1) := DiskInput ba × DiskVector (show 1 < a by linarith)

def freeLower (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) : FreeArgs ba →L[ℝ] FreeArgs bb :=
  (lowerInput ba bb h).prodMap (lowerVector (by linarith) (by linarith) h)

theorem force_split (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) (k : ℕ)
    {X : XY → DiskInput bb} (hX : ContDiff ℝ (↑(2*k+2 : ℕ)) X)
    (hw : ∀ p : XY, rad p ≤ 1/2 → ∀ x, weightValue bb (diskArgs bb (X p)).2 x = density (x+p))
    (U : XY → XY) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    (∀ p x : XY, x ∈ closedRegion 2 →
      deform (vectorValue hb (diskArgs bb (X p)).1) x = deform U (x+p)) →
    ∀ w, LapState hb (k+1) U w → ∀ (B : XY → DiskVector hb), ContDiff ℝ (↑(2*k+2 : ℕ)) B →
    ∀ z : DiskVector hb, (∃ v, lap^[k+1] B 0 = z + lowerVector ha hb h v) →
    ∃ v, lap^[k+1] (fun p => (X p,B p)) 0 =
      (changeShape bb w.1.val.1,z) + freeLower ba bb h v := by
  intro ha hb he w hl B hB z hz
  rw [← Nat.mul_succ] at hX hB
  have hp := position_power k bb hX U (fun x hx => Eventually.of_forall fun p =>
    he p x ((arc_disk (r:=2) (by norm_num)).mpr hx.le)) w hl
  obtain ⟨u,hu⟩ := weight_power ba bb h (k+1) hX.contDiffAt hw
  obtain ⟨v,hv⟩ := hz
  refine ⟨((0,u),v),?_⟩
  rw [lap_product (k+1) hX hB]
  refine Prod.ext ?_ hv
  change diskArgs bb (lap^[k+1] X 0) =
    (w.1.val.1 + lowerVector ha hb h 0,0 + lowerWeight ba bb (by linarith) u)
  rw [map_zero,add_zero,zero_add]
  exact Prod.ext hp hu

end Dust.Spectral.Spatial
