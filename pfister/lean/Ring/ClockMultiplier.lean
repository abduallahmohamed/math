import Ring.DiskMultiplier
import Ring.GraphUnique
import Ring.CenterMap

noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 800000

def clockDisk (h : 1 < a) := (smooth_disk h speed_smooth).choose

def horizontal (h : 1 < a) : DiskVector h :=
  ((smooth_disk h (contDiff_const (c := (1:ℝ)))).choose,0)

def clockTimes (h : 1 < a) :=
  (diskMul h (clockDisk h)).prodMap (diskMul h (clockDisk h))

lemma clockTimes_apply (h : 1 < a) (V : DiskVector h) {x : XY} (hx : x ∈ closedRegion 2) :
    vectorValue h (clockTimes h V) x = speedSq x • vectorValue h V x := by
  have he : diskValue h (clockDisk h) x = speedSq x := (smooth_disk h speed_smooth).choose_spec _ hx
  change (diskValue h (diskMul h (clockDisk h) V.1) x,
    diskValue h (diskMul h (clockDisk h) V.2) x) = _
  rw [diskMul_apply h _ _ _ hx,diskMul_apply h _ _ _ hx,he]
  rfl

lemma horizontal_apply (h : 1 < a) {x : XY} (hx : x ∈ closedRegion 2) :
    vectorValue h (horizontal h) x = (1,0) := by
  refine Prod.ext ((smooth_disk h (contDiff_const (c := (1:ℝ)))).choose_spec _ hx) ?_
  simp [horizontal,vectorValue,diskValue]

lemma clock_positive (x : XY) : 0 < speedSq x := by
  have hp := normalizedWeight_spec.1
  have hs : 0 ≤ rad x := Real.sqrt_nonneg _
  unfold speedSq
  rcases hs.eq_or_lt with he|he
  · rw [← he,hp.p_core le_rfl (by norm_num)]
    exact mul_pos Real.pi_pos (hp.pos _ ⟨le_rfl,one_pos⟩)
  exact hp.p_pos he

def clockInverse (h : 1 < a) :=
  (smooth_disk h (speed_smooth.inv (fun x => (clock_positive x).ne'))).choose

def clockDivide (h : 1 < a) :=
  (diskMul h (clockInverse h)).prodMap (diskMul h (clockInverse h))

lemma clockDivide_apply (h : 1 < a) (V : DiskVector h) {x : XY} (hx : x ∈ closedRegion 2) :
    vectorValue h (clockDivide h V) x = (speedSq x)⁻¹ • vectorValue h V x := by
  have he : diskValue h (clockInverse h) x = (speedSq x)⁻¹ :=
    (smooth_disk h (speed_smooth.inv (fun x => (clock_positive x).ne'))).choose_spec _ hx
  change (diskValue h (diskMul h (clockInverse h) V.1) x,
    diskValue h (diskMul h (clockInverse h) V.2) x) = _
  rw [diskMul_apply h _ _ _ hx,diskMul_apply h _ _ _ hx,he]
  rfl

def clockEquiv (h : 1 < a) : DiskVector h ≃L[ℝ] DiskVector h :=
  ContinuousLinearEquiv.ofContinuousLinearMap (clockTimes h) (clockDivide h)
    (by
      apply ContinuousLinearMap.ext
      intro V
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
      apply vectorValue_ext
      intro x hx
      rw [clockTimes_apply h _ hx,clockDivide_apply h _ hx,smul_inv_smul₀ (clock_positive x).ne'])
    (by
      apply ContinuousLinearMap.ext
      intro V
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
      apply vectorValue_ext
      intro x hx
      rw [clockDivide_apply h _ hx,clockTimes_apply h _ hx,inv_smul_smul₀ (clock_positive x).ne'])

end Dust.Spectral
