import Ring.NewtonValues
import Ring.FiniteMotion
import Ring.FiniteRingField
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}
open Dust.Spin

theorem SolvedTube.newton_slice
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hm : ChartMirror Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    {N : StateAt k → mirrorDisk k × ℝ} (hnv : NewtonValues k ε z N) :
    ∀ᶠ w in 𝓝 z, RepresentsMotion k ε Y z (fun q => branchMetric hs 8 (v q) (φ q))
      (0,w) (N w) := by
  obtain ⟨M,_,hM⟩ := h.residual he hy hm hp ha hn heq
  have ht : Tendsto (fun w => ((0:ℝ),w)) (𝓝 z) (𝓝 ((0:ℝ),z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hv : Tendsto v (𝓝 ((0:ℝ),z)) (𝓝 0) := h.motion.2.1 ▸ h.motion.1.continuousAt.tendsto
  have hc (a : DiskVector k) : Continuous (vectorValue k a) :=
    ((disk_c2 ha a.1).prodMk (disk_c2 ha a.2)).continuous
  filter_upwards [hnv,ht.eventually hM,ht.eventually h.labels,ht.eventually h.law,
    ht.eventually h.classical,ht.eventually (hv.eventually (branch_decay_local hs 8)),
    continuousAt_snd.eventually (lt_mem_nhds hp)] with w hw hrep hlabel hl hb hdec hwpos
  obtain ⟨⟨c,hc'⟩,hcenter,hval⟩ := hw
  let W := stateChart k Y z (0,w)
  let u := vectorValue k (positionPart k w)
  have hw' : ChartOK W := ⟨hlabel.1,hlabel.2.1⟩
  have he' : EqOn W u (closedRegion 2) := turn_agree (x := ((0:ℝ),z))
    (V := fun y : ℝ × StateAt k => positionPart k y.2) heq (0,w)
  have hd : ContDiff ℝ 1 (deform W) := (state_deform_c2 ha hy z (0,w)).of_le (by norm_num)
  have hj : ∀ p, rad p < 1 → 0 < areaAt W p := by
    intro p hrad
    rw [areaAt,(chart_germ he' hrad).fderiv_eq (𝕜 := ℝ)]
    exact hc'.positive p
  have hf := finite_motion he hw' hd hj (le_of_lt hwpos) hl hb (hdec (φ (0,w)))
  refine ⟨EqOn.trans (disk_ae_eq (hc _) (hc _) ?_) hrep.1,hcenter⟩
  filter_upwards [hval] with p hval'
  intro hmem
  rw [hrep.1 hmem,hval' hmem]
  change _ = regularMotion 0 ε w.2 W _ p
  have ht' : turnAccel (deform W) p = vectorValue k w.1.val.2 p - p :=
    state_accel_value ha hy heq (0,w) p hmem
  rw [hf p hmem,ht',ringField_agree ε he' hmem,radiusAt,show deform W p = deform u p from congrArg (p + ·) (he' hmem)]

end Dust.Spectral.Spatial
