import Ring.ForceLevels
import Ring.LowerInput
import Ring.ShiftBalance
noncomputable section
open Dust.Finite Dust.Clock Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
open ForceLevels
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

def weightRead {a : ℝ} (h : 1 < a) (x : XY) : WeightH h →L[ℝ] ℝ :=
  (realAt h (Finite.xy.symm x)).comp ((realPlane h).subtypeL.comp
    (vanish h (closedRegion (3/2))ᶜ).subtypeL)

theorem weight_power {a b : ℝ} (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (k : ℕ) {X : XY → DiskInput bb} (hc : ContDiffAt ℝ (↑(2*k : ℕ)) X 0)
    (hx : ∀ p : XY, rad p ≤ 1/2 → ∀ x, weightValue bb (diskArgs bb (X p)).2 x = density (x+p)) :
    ∃ v : WeightH ba, (diskArgs bb (lap^[k] X 0)).2 = lowerWeight ba bb (by linarith) v := by
  let Y := fun p => shiftDensity ba (Finite.xy.symm p)
  have hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0 :=
    (contDiff_infty.mp ((shiftDensity_smooth ba).comp Finite.xy.symm.contDiff) (2*k)).contDiffAt
  have hr : ∀ᶠ p in 𝓝 (0:XY), rad p < 1/2 :=
    rad_cont.continuousAt.eventually (gt_mem_nhds (by norm_num [rad] : rad 0 < 1/2))
  refine ⟨lap^[k] Y 0,weight_ext ?_⟩
  rw [lower_weight_value]
  funext x
  let L : DiskInput bb →L[ℝ] ℝ := (weightRead bb x).comp
    (ContinuousLinearMap.snd ℝ (DiskVector (show 1 < b by linarith)) (WeightH bb))
  change L (lap^[k] X 0) = weightRead ba x (lap^[k] Y 0)
  refine (lap_read (r:=density) k x L hc (hr.mono fun p hp => hx p hp.le x)).trans ?_
  symm
  apply lap_read k x _ hy
  filter_upwards [hr] with p hp
  have hv : ‖Finite.xy.symm p‖ ≤ 1/2 := by
    rw [← xy_rad_eq_norm,ContinuousLinearEquiv.apply_symm_apply]
    exact hp.le
  change weightValue ba (shiftDensity ba (Finite.xy.symm p)) x = _
  simpa using shiftDensity_apply ba hv x

end Dust.Spectral.Spatial
