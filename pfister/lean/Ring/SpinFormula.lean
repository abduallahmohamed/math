import Ring.CubicSpin
noncomputable section
open Dust.Finite Set
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

lemma radiusShift_apply (h : 1 < a) (q : ℝ × (motionGraph h × ℝ)) (x : XY)
    (hx : x ∈ closedRegion 2) :
    diskValue h (radiusShift h q) x =
      q.1 * (deform (vectorValue h (positionPart h q.2)) x).1 := by
  have he : diskValue h (xCoord h) x = x.1 :=
    (smooth_disk h (contDiff_fst (E:=ℝ) (F:=ℝ))).choose_spec _ hx
  unfold diskValue at he
  simp [radiusShift,diskValue,he,deform,vectorValue,mul_add]

theorem cubicSpin_apply (h : 1 < a) (q : ℝ × (motionGraph h × ℝ))
    (hv : ‖diskMul h (radiusShift h q)‖ < 1) (x : XY) (hx : x ∈ closedRegion 2) :
    vectorValue h (cubicSpin h q) x =
      (q.2.2 / (1 + q.1 * (deform (vectorValue h (positionPart h q.2)) x).1)^3,0) := by
  let b := (horizontal h).1
  let B := spinInv h (radiusShift h q)
  let r := 1 + diskValue h (radiusShift h q) x
  have hb : diskValue h b x = 1 := congrArg Prod.fst (horizontal_apply h hx)
  have hinv (v : DiskH h) : r * diskValue h (B v) x = diskValue h v x :=
    spinInv_apply h _ hv v x hx
  have he : r ^ 3 * diskValue h (B (B (B b))) x = 1 := by
    rw [pow_succ,pow_two,mul_assoc,mul_assoc,hinv,hinv,hinv,hb]
  have hr : r^3 ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hd : q.2.2 * diskValue h (B (B (B b))) x = q.2.2 / r^3 := by
    rw [eq_div_iff hr,mul_assoc,mul_comm _ (r^3),he,mul_one]
  rw [← radiusShift_apply h q x hx,← hd]
  change vectorValue h (q.2.2 • (B (B (B b)),0)) x = _
  simp [vectorValue,diskValue]

theorem cubicSpin_mirror (h : 1 < a) (q : ℝ × (motionGraph h × ℝ))
    (hv : ‖diskMul h (radiusShift h q)‖ < 1) :
    cubicSpin h q ∈ mirrorDisk h := by
  intro x hx
  have hm : Reflection h (positionPart h q.2) := q.2.1.property.1
  rw [cubicSpin_apply h q hv _ (mirror_mem hx),cubicSpin_apply h q hv x hx]
  simp [deform,hm x hx]

theorem cubicSpin_zero (h : 1 < a) (z : motionGraph h × ℝ) :
    cubicSpin h (0,z) = z.2 • horizontal h := by
  have he (b : DiskH h) : spinInv h 0 b = b := by
    have hz : ‖diskMul h 0‖ < 1 := by
      have hz₀ : diskMul h 0 = 0 := by simp [diskMul]
      rw [hz₀]
      erw [norm_zero (E := DiskH h →L[ℝ] DiskH h)]
      exact zero_lt_one
    have ht : spinInv h 0 b + diskMul h 0 (spinInv h 0 b) = b := op_inv_apply _ hz b
    simpa [diskMul] using ht
  simp [cubicSpin,radiusShift,he,horizontal]

end Dust.Spectral
