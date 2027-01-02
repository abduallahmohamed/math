import Ring.MotionFamily
import Ring.StateProjection

noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

private theorem motion_germ {W Y : XY → XY} (h : EqOn W Y (closedRegion 2))
    {p : XY} (hp : rad p < 2) (δ ε t : ℝ) (U : Metric) :
    regularMotion δ ε t W U p = regularMotion δ ε t Y U p := by
  have hg : deform W =ᶠ[𝓝 p] deform Y := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    rw [deform,deform,h (show q ∈ closedRegion 2 from (Real.sqrt_le_iff.mp hq.le).2)]
  have ht {f g : XY → ℝ} (heq : f =ᶠ[𝓝 p] g) : turnD f =ᶠ[𝓝 p] turnD g := by
    filter_upwards [heq.fderiv (𝕜:=ℝ)] with q hq
    rw [turnD,turnD,hq]
  have heq : turnAccel (deform W) p = turnAccel (deform Y) p :=
    Prod.ext (ht (ht (hg.fun_comp Prod.fst))).self_of_nhds
      (ht (ht (hg.fun_comp Prod.snd))).self_of_nhds
  simp only [regularMotion,heq,atMeridian,radiusAt,sectionVelocity,hg.self_of_nhds,
    hg.fderiv_eq (𝕜:=ℝ)]

/-- Equality of physical fields and agreement of labels on the disk suffice
for equality of projected residuals, including their centering components. -/
theorem lower_rep {s t ε : ℝ} {h : 1 < s} {k : 1 < t} {l : t ≤ s}
    {Y : XY → XY} {z : StateAt h} {y : ℝ × StateAt h}
    {B : ℝ × StateAt h → Metric} {B' : ℝ × StateAt k → Metric}
    {w : mirrorDisk h × ℝ} {w' : mirrorDisk k × ℝ}
    (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2))
    (hb : B y = B' (stateProjection h k l y))
    (hw : RepresentsMotion h ε Y z B y w)
    (hw' : RepresentsMotion k ε Y (lowerState h k l z) B' (stateProjection h k l y) w') :
    lowerOutput h k l (mirrorIn h w) = mirrorIn k w' := by
  have hy := stateChart_agree k l ha y
  rw [stateProjection_apply] at hy hb hw'
  apply Prod.ext
  · change lowerVector h k l w.1.val = w'.1.val
    apply vectorValue_ext
    have hc (v : DiskVector k) := (vector_finite k 0 (by simpa using k) v).continuous
    apply closed_disk_eq (hc _) (hc _)
    intro p hp
    have hm : p ∈ closedRegion 2 := (Real.sqrt_le_iff.mp hp.le).2
    rewrite [lowerVector_value _ _ _ _ hm,hw.1 hm,hw'.1 hm,stateMotion,stateMotion,hb]
    have he := motion_germ hy hp y.1 ε y.2.2
      (poissonMetric (B' (y.1,lowerState h k l y.2)))
    simp only [lower_t]
    exact he
  · change w.2 = w'.2
    rewrite [hw.2,hw'.2,centerMap_apply,centerMap_apply]
    simp only [lower_position,lower_center]

end Dust.Spectral.Spatial
