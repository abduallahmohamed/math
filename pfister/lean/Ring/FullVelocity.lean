import Ring.FieldAt
import Ring.GraphVelocity

noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {s : ℝ} {h : 1 < s} {Y : XY → XY}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {Z : E → motionGraph h}

/-- On the closed disk the chart and the graph representative have the same
derivative. The identity term contributes the rigid rotation of the label. -/
private theorem velocity_value (hs : 1 < s-2) (z : motionGraph h)
    {W : XY → XY} (hd : ContDiff ℝ 1 (deform W))
    (he : EqOn W (vectorValue h z.val.1) (closedRegion 2))
    (p : XY) (hp : p ∈ closedRegion 2) :
    sectionVelocity W p = Real.sqrt (speedSq p) •
      ((-p.2,p.1) + vectorValue h (graphVelocity h z) p) := by
  let X := vectorValue h z.val.1
  have hx : ContDiff ℝ 1 X :=
    (arc_eval h hs).comp (f := fun q : XY => (z.val.1,q)) (contDiff_const.prodMk contDiff_id)
  have dx := (hx.differentiable one_ne_zero p).hasFDerivAt
  have eq : EqOn (deform W) (id + X) (closedRegion 2) :=
    fun q hq => congrArg (q + ·) (he hq)
  have hder := (arc_uniqueDiff p hp).eq
    (hd.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt
    (((hasFDerivAt_id (𝕜 := ℝ) p).add dx).hasFDerivWithinAt.congr eq (eq hp))
  have hv : velocity X p = fderiv ℝ X p (-p.2,p.1) := by
    unfold velocity turnD
    rw [dx.fst.fderiv,dx.snd.fderiv]
    rfl
  rw [sectionVelocity,hder,add_apply,ContinuousLinearMap.id_apply,
    graphVelocity_value hs z p hp,hv]

/-- The motion graph supplies the angular derivative without reducing the
Sobolev order. The fixed clock factor acts by bounded multiplication. -/
theorem turn_velocity (hs : 1 < s-2) (hy : BaselineChart Y)
    (hz : ContDiffAt ℝ ∞ Z x)
    (ha : EqOn Y (vectorValue h (Z x).val.1) (closedRegion 2)) :
    DiskFamily h x (fun y p =>
      (sectionVelocity (turnChart h Y x (fun q => (Z q).val.1) y) p).1) ∧
    DiskFamily h x (fun y p =>
      (sectionVelocity (turnChart h Y x (fun q => (Z q).val.1) y) p).2) := by
  let V := fun q => (Z q).val.1
  let B := graphVelocity h ∘ Z
  have hb : ContDiffAt ℝ ∞ B x := (graphVelocity h).contDiff.contDiffAt.comp x hz
  have he (y : E) (p : XY) (hp : p ∈ closedRegion 2) :=
    velocity_value hs (Z y) (turn_c1 hs hy x V y) (turn_agree (V := V) (x := x) ha y) p hp
  obtain ⟨a,ha₁⟩ := smooth_disk h (contDiff_snd (E := ℝ) (F := ℝ)).neg
  obtain ⟨b,hb₁⟩ := smooth_disk h (contDiff_fst (E := ℝ) (F := ℝ))
  obtain ⟨c,hc⟩ := smooth_disk h (speed_smooth.sqrt fun p => (clock_positive p).ne')
  refine ⟨⟨fun y => diskMul h c (a + (B y).1),
    (diskMul h c).contDiff.contDiffAt.comp x (contDiffAt_const.add hb.fst),?_⟩,
    ⟨fun y => diskMul h c (b + (B y).2),
    (diskMul h c).contDiff.contDiffAt.comp x (contDiffAt_const.add hb.snd),?_⟩⟩
  · filter_upwards with y
    intro p hp
    rw [diskMul_apply h c _ p hp,hc p hp,he y p hp,Prod.smul_fst,Prod.fst_add]
    change _ * _ = _ * (-p.2 + diskValue h (B y).1 p)
    rw [← show diskValue h a p = -p.2 from ha₁ p hp]
    simp [diskValue]
  filter_upwards with y
  intro p hp
  rw [diskMul_apply h c _ p hp,hc p hp,he y p hp,Prod.smul_snd,Prod.snd_add]
  change _ * _ = _ * (p.1 + diskValue h (B y).2 p)
  rw [← show diskValue h b p = p.1 from hb₁ p hp]
  simp [diskValue]

theorem state_velocity (hs : 1 < s-2) (hy : BaselineChart Y)
    {z : StateAt h} (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2)) :
    DiskFamily h ((0:ℝ),z) (fun y p => (sectionVelocity (stateChart h Y z y) p).1) ∧
    DiskFamily h ((0:ℝ),z) (fun y p => (sectionVelocity (stateChart h Y z y) p).2) :=
  turn_velocity (Z := fun y : ℝ × StateAt h => y.2.1) (x := ((0:ℝ),z))
    hs hy contDiffAt_snd.fst ha

end Dust.Spectral.Spatial
