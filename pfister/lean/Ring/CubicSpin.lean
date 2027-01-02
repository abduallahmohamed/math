import Ring.FlatResidual
import Ring.Divide
noncomputable section
open Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

def xCoord (h : 1 < a) : DiskH h :=
  (smooth_disk h (contDiff_fst (E:=ℝ) (F:=ℝ))).choose

def radiusShift (h : 1 < a) (q : ℝ × (motionGraph h × ℝ)) :=
  q.1 • (xCoord h + (positionPart h q.2).1)

def spinInv (h : 1 < a) (v : DiskH h) :=
  ContinuousLinearMap.inverse (ContinuousLinearMap.id ℝ (DiskH h) + diskMul h v)

def cubicSpin (h : 1 < a) (q : ℝ × (motionGraph h × ℝ)) : DiskVector h :=
  let B := spinInv h (radiusShift h q)
  q.2.2 • (B (B (B (horizontal h).1)),0)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma op_inv_smooth :
    ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (ContinuousLinearMap.id ℝ E) := by
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  exact contDiffAt_ringInverse ℝ (1 : (E →L[ℝ] E)ˣ)
lemma op_inv_apply (A : E →L[ℝ] E) (ha : ‖A‖ < 1) (b : E) :
    let B := ContinuousLinearMap.inverse (ContinuousLinearMap.id ℝ E + A)
    B b + A (B b) = b := by
  have hu : IsUnit (1 + A) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (show ‖-A‖ < 1 by simpa using ha)
  have hh := Ring.mul_inverse_cancel _ hu
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at hh
  exact DFunLike.congr_fun hh b
end

lemma spinInv_smooth (h : 1 < a) : ContDiffAt ℝ ∞ (spinInv h) 0 := by
  let T := fun v => ContinuousLinearMap.id ℝ (DiskH h) + diskMul h v
  have ht : ContDiff ℝ ∞ T := by
    apply contDiff_const.add
    unfold diskMul
    exact contDiff_const.clm_comp (((strongMul h).contDiff.comp
      (extendH h).contDiff).clm_comp contDiff_const)
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (T 0) := by
    have hz : T 0 = ContinuousLinearMap.id ℝ (DiskH h) := by simp [T,diskMul]
    rw [hz]
    exact op_inv_smooth
  exact hi.comp 0 ht.contDiffAt

lemma radiusShift_smooth (h : 1 < a) : ContDiff ℝ ∞ (radiusShift h) :=
  contDiff_fst.smul (contDiff_const.add (((positionPart h).contDiff.comp contDiff_snd).fst))

theorem cubicSpin_smooth (h : 1 < a) : ContDiffAt ℝ ∞ (cubicSpin h) (0,0) := by
  have ht : ContDiffAt ℝ ∞ (spinInv h) (radiusShift h (0,0)) := by
    simpa [radiusShift] using spinInv_smooth h
  have hb := ht.comp (0,0) (radiusShift_smooth h).contDiffAt
  exact (contDiffAt_snd.snd).smul ((hb.clm_apply (hb.clm_apply
    (hb.clm_apply contDiffAt_const))).prodMk contDiffAt_const)

lemma spinInv_apply (h : 1 < a) (v : DiskH h) (hv : ‖diskMul h v‖ < 1)
    (b : DiskH h) (x : XY) (hx : x ∈ closedRegion 2) :
    (1 + diskValue h v x) * diskValue h (spinInv h v b) x = diskValue h b x := by
  have he : spinInv h v b + diskMul h v (spinInv h v b) = b := op_inv_apply _ hv b
  have he' := congrArg (fun w => diskValue h w x) he
  rw [add_mul,one_mul,← diskMul_apply h _ _ x hx]
  simpa [diskValue] using he'

end Dust.Spectral
