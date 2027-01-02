import Ring.FullVelocity

noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {s : ℝ} {h : 1 < s} {Y : XY → XY}

private theorem disk_vector_c2 (hs : 1 < s-2) (u : DiskVector h) :
    ContDiff ℝ 2 (vectorValue h u) :=
  (disk_c2 hs u.1).prodMk (disk_c2 hs u.2)

theorem state_deform_c2 (hs : 1 < s-2) (hy : BaselineChart Y) (z : StateAt h)
    (y : ℝ × StateAt h) : ContDiff ℝ 2 (deform (stateChart h Y z y)) :=
  contDiff_id.add ((hy.smooth.of_le (by simp)).add
    ((diskCutoff_smooth.of_le (by simp)).smul
      (disk_vector_c2 hs (positionPart h y.2 - positionPart h z))))

private theorem turn_on_disk {f g : XY → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (he : EqOn f g (closedRegion 2)) : EqOn (turnD f) (turnD g) (closedRegion 2) := by
  intro p hp
  have hd := (arc_uniqueDiff p hp).eq
    (hf.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt
    ((hg.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt.congr he (he hp))
  rw [turnD,turnD,hd]

private theorem turn_twice_on_disk {f g : XY → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : EqOn f g (closedRegion 2)) :
    EqOn (turnD (turnD f)) (turnD (turnD g)) (closedRegion 2) :=
  turn_on_disk (turnD_c1 hf) (turnD_c1 hg)
    (turn_on_disk (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) he)

/-- The acceleration coordinate describes the displacement. The identity part
of the deformation contributes the centripetal term at each label. -/
theorem state_accel_value (hs : 1 < s-2) (hy : BaselineChart Y) {z : StateAt h}
    (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2))
    (y : ℝ × StateAt h) (p : XY) (hp : p ∈ closedRegion 2) :
    turnAccel (deform (stateChart h Y z y)) p = vectorValue h y.2.1.val.2 p - p := by
  have hw := state_deform_c2 hs hy z y
  have hv : ContDiff ℝ 2 (deform (vectorValue h y.2.1.val.1)) :=
    contDiff_id.add (disk_vector_c2 hs _)
  have he : EqOn (deform (stateChart h Y z y)) (deform (vectorValue h y.2.1.val.1))
      (closedRegion 2) := fun q hq => congrArg (q + ·)
    (turn_agree (V := fun w : ℝ × StateAt h => positionPart h w.2) (x := ((0:ℝ),z)) ha y hq)
  rw [← graph_turnD hs y.2.1 p hp]
  exact Prod.ext
    (turn_twice_on_disk hw.fst hv.fst (fun q hq => congrArg Prod.fst (he hq)) hp)
    (turn_twice_on_disk hw.snd hv.snd (fun q hq => congrArg Prod.snd (he hq)) hp)

theorem state_acceleration (hs : 1 < s-2) (hy : BaselineChart Y) {z : StateAt h}
    (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2)) :
    DiskFamily h ((0:ℝ),z) (fun y p =>
      (speedSq p • turnAccel (deform (stateChart h Y z y)) p).1) ∧
    DiskFamily h ((0:ℝ),z) (fun y p =>
      (speedSq p • turnAccel (deform (stateChart h Y z y)) p).2) := by
  let B := fun y : ℝ × StateAt h => y.2.1.val.2
  have hb : ContDiffAt ℝ ∞ B ((0:ℝ),z) :=
    ((motionGraph h).subtypeL.contDiff.contDiffAt.comp ((0:ℝ),z) contDiffAt_snd.fst).snd
  obtain ⟨a,ha₁⟩ := smooth_disk h (contDiff_fst (E := ℝ) (F := ℝ))
  obtain ⟨b,hb₁⟩ := smooth_disk h (contDiff_snd (E := ℝ) (F := ℝ))
  obtain ⟨c,hc⟩ := smooth_disk h speed_smooth
  refine ⟨⟨fun y => diskMul h c ((B y).1 - a),
    (diskMul h c).contDiff.contDiffAt.comp _ (hb.fst.sub contDiffAt_const),?_⟩,
    ⟨fun y => diskMul h c ((B y).2 - b),
    (diskMul h c).contDiff.contDiffAt.comp _ (hb.snd.sub contDiffAt_const),?_⟩⟩
  · filter_upwards with y
    intro p hp
    rw [diskMul_apply h c _ p hp,hc p hp,state_accel_value hs hy ha y p hp,
      Prod.smul_fst,Prod.fst_sub]
    change _ * _ = _ * (diskValue h (B y).1 p - p.1)
    rw [← show diskValue h a p = p.1 from ha₁ p hp]
    simp [diskValue]
  filter_upwards with y
  intro p hp
  rw [diskMul_apply h c _ p hp,hc p hp,state_accel_value hs hy ha y p hp,
    Prod.smul_snd,Prod.snd_sub]
  change _ * _ = _ * (diskValue h (B y).2 p - p.2)
  rw [← show diskValue h b p = p.2 from hb₁ p hp]
  simp [diskValue]

end Dust.Spectral.Spatial
