import Ring.FullVelocity
import Ring.JetPlacement

noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {s : ℝ}

private def rigidTurn (h : 1 < s) : DiskVector h :=
  ((smooth_disk h (contDiff_snd (E := ℝ) (F := ℝ)).neg).choose,
    (smooth_disk h (contDiff_fst (E := ℝ) (F := ℝ))).choose)

private def rootClock (h : 1 < s) : DiskVector h →L[ℝ] DiskVector h :=
  let c := (smooth_disk h (speed_smooth.sqrt fun x => (clock_positive x).ne')).choose
  (diskMul h c).prodMap (diskMul h c)

private theorem rootClock_value (h : 1 < s) (v : DiskVector h) (x : XY)
    (hx : x ∈ closedRegion 2) :
    vectorValue h (rootClock h v) x = Real.sqrt (speedSq x) • vectorValue h v x := by
  let c := (smooth_disk h (speed_smooth.sqrt fun y => (clock_positive y).ne')).choose
  have hc : diskValue h c x = Real.sqrt (speedSq x) :=
    (smooth_disk h (speed_smooth.sqrt fun y => (clock_positive y).ne')).choose_spec x hx
  change (diskValue h (diskMul h c v.1) x,diskValue h (diskMul h c v.2) x) = _
  rw [diskMul_apply h _ _ _ hx,diskMul_apply h _ _ _ hx,hc]
  rfl

def freeGraph (h : 1 < s) (z : motionGraph h) : DiskVector h :=
  rootClock h (rigidTurn h) + ((rootClock h).comp (graphVelocity h)) z

theorem freeGraph_smooth (h : 1 < s) : ContDiff ℝ ∞ (freeGraph h) :=
  contDiff_const.add ((rootClock h).comp (graphVelocity h)).contDiff

theorem freeGraph_value (h : 1 < s) (z : motionGraph h) (x : XY)
    (hx : x ∈ closedRegion 2) :
    vectorValue h (freeGraph h z) x = Real.sqrt (speedSq x) •
      ((-x.2,x.1) + vectorValue h (graphVelocity h z) x) := by
  have hr : vectorValue h (rigidTurn h) x = (-x.2,x.1) :=
    Prod.ext ((smooth_disk h (contDiff_snd (E := ℝ) (F := ℝ)).neg).choose_spec x hx)
      ((smooth_disk h (contDiff_fst (E := ℝ) (F := ℝ))).choose_spec x hx)
  have ha (u v : DiskVector h) :
      vectorValue h (u+v) x = vectorValue h u x + vectorValue h v x :=
    map_add (vectorAtPoint h x) u v
  rw [freeGraph,ha,ContinuousLinearMap.comp_apply,rootClock_value h _ x hx,
    rootClock_value h _ x hx,hr,smul_add]

theorem freeGraph_deriv (h : 1 < s) (z w : motionGraph h) (x : XY)
    (hx : x ∈ closedRegion 2) :
    vectorValue h (fderiv ℝ (freeGraph h) z w) x =
      Real.sqrt (speedSq x) • vectorValue h (graphVelocity h w) x := by
  have hd : HasFDerivAt (freeGraph h) ((rootClock h).comp (graphVelocity h)) z :=
    ((rootClock h).comp (graphVelocity h)).hasFDerivAt.const_add _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,rootClock_value h _ x hx]

theorem freeGraph_agree {h : 1 < s} (hs : 1 < s-2) (z : motionGraph h)
    {U : XY → XY} (hd : ContDiff ℝ 1 (deform U))
    (he : EqOn U (vectorValue h z.val.1) (closedRegion 2))
    (x : XY) (hx : x ∈ closedRegion 2) :
    vectorValue h (freeGraph h z) x = sectionVelocity U x := by
  let X := vectorValue h z.val.1
  have hc : ContDiff ℝ 1 X :=
    (arc_eval h hs).comp (f := fun q : XY => (z.val.1,q)) (contDiff_const.prodMk contDiff_id)
  have dx := (hc.differentiable one_ne_zero x).hasFDerivAt
  have eq : EqOn (deform U) (id + X) (closedRegion 2) :=
    fun q hq => congrArg (q + ·) (he hq)
  have hder := (arc_uniqueDiff x hx).eq
    (hd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
    (((hasFDerivAt_id (𝕜 := ℝ) x).add dx).hasFDerivWithinAt.congr eq (eq hx))
  have hv : velocity X x = fderiv ℝ X x (-x.2,x.1) := by
    unfold velocity turnD
    rw [dx.fst.fderiv,dx.snd.fderiv]
    rfl
  rw [freeGraph_value h z x hx,sectionVelocity,hder,add_apply,ContinuousLinearMap.id_apply,
    graphVelocity_value hs z x hx,hv]

end Dust.Spectral.Spatial
