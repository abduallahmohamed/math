import Ring.ForceLevels

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
open ForceLevels
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private lemma affine_lap_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : XY → E} {r : XY → ℝ} (k : ℕ) (x : XY) (P : E →L[ℝ] ℝ) (L : XY →L[ℝ] ℝ)
    (hX : ContDiff ℝ (↑(2*(k+1) : ℕ)) X)
    (he : ∀ᶠ p in 𝓝 0, P (X p) - L p = r (x+p)) :
    P (lap^[k+1] X 0) = labelLap^[k+1] r x := by
  rw [Nat.mul_succ] at hX
  let Y := fun p => (P ∘ X) p - L p
  have hy : ContDiff ℝ (↑(2*k+2 : ℕ)) Y := (P.contDiff.comp hX).sub L.contDiff
  have hd (v : XY) : dir v Y = fun p => P (dir v X p) - L v := by
    funext p
    have hx := (hX.differentiable (by simp) p).hasFDerivAt
    unfold dir Y
    rw [((P.hasFDerivAt.comp p hx).fun_sub L.hasFDerivAt).fderiv]
    rfl
  have hdd (v : XY) (p : XY) : dir v (dir v Y) p = P (dir v (dir v X) p) := by
    have hc : ContDiff ℝ (↑(2*k+1 : ℕ)) (dir v X) :=
      (hX.fderiv_right (by norm_num [add_assoc])).clm_apply contDiff_const
    have hp := P.hasFDerivAt.comp p (hc.differentiable (by simp) p).hasFDerivAt
    rw [hd]
    change fderiv ℝ (fun q => (P ∘ dir v X) q - L v) p v = _
    rw [fderiv_sub_const,hp.fderiv]
    rfl
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply (f:=labelLap)]
  apply lap_read k x P (lap_cd hX.contDiffAt)
  let I := ContinuousLinearMap.id ℝ ℝ
  have H (v : XY) := dir_read (r:=labelDir v r) v x I (dir_cd v hy.contDiffAt)
    (dir_read (r:=r) v x I hy.contDiffAt he)
  filter_upwards [H (1,0),H (0,1)] with p h₁ h₂
  rw [lap,Pi.add_apply,map_add,← hdd,← hdd,labelLap,← h₁,← h₂]
  rfl

variable {b : ℝ}

theorem position_power (k : ℕ) (bb : 1 < b-1) {X : XY → DiskInput bb}
    (hX : ContDiff ℝ (↑(2*(k+1) : ℕ)) X) (U : XY → XY) :
    let hb : 1 < b := by linarith
    (∀ x, rad x < 2 → ∀ᶠ p in 𝓝 (0:XY),
      deform (vectorValue hb (diskArgs bb (X p)).1) x = deform U (x+p)) →
    ∀ w, LapState hb (k+1) U w → (diskArgs bb (lap^[k+1] X 0)).1 = w.1.val.1 := by
  intro hb he w hw
  have hc (v : DiskVector hb) : Continuous (vectorValue hb v) :=
    (shape_c1 (lift_shape bb (v,diskDensity bb))).continuous
  apply vectorValue_ext
  apply closed_disk_eq (hc _) (hc _)
  intro x hx
  rw [← hw.2.1 ((arc_disk (by norm_num)).mpr hx.le)]
  let P := shapeAtPoint bb x
  have h (L : XY →L[ℝ] ℝ) := affine_lap_read (r:=fun q => L (U q)) k x (L.comp P) L hX
    ((he x hx).mono fun p hp => by
      change x + P (X p) = x + p + U (x+p) at hp
      rw [add_assoc] at hp
      rw [ContinuousLinearMap.comp_apply,add_left_cancel hp,map_add,add_sub_cancel_left])
  exact Prod.ext (h (ContinuousLinearMap.fst ℝ ℝ ℝ)) (h (ContinuousLinearMap.snd ℝ ℝ ℝ))

end Dust.Spectral
