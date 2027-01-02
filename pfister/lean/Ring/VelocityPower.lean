import Ring.SpeedPower
import Ring.VelocityOrder

noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Set
open scoped ContDiff
namespace Dust.Spectral
variable {b s : ℝ} {U : XY → XY}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

lemma labelPair_velocity (k : ℕ) (hf : ContDiff ℝ (↑(2*k+1 : ℕ)) U) :
    labelPair k (velocity U) = velocity (labelPair k U) := by
  funext p
  exact Prod.ext (congrFun (labelLap_iter_turn k hf.fst) p)
    (congrFun (labelLap_iter_turn k hf.snd) p)

private lemma velocity_power_aux (k : ℕ) (hb : 3 < b)
    {hs : 1 < s} (hl : b+2*k ≤ s) (hf : PlanePair hs (velocity U))
    (hu : Differentiable ℝ U) :
    let ha : 1 < b+1 := by linarith
    ∃ V : DiskVector ha, EqOn
      (fun p => labelPair k (sectionVelocity U) p -
        Real.sqrt (speedSq p) • labelPair k (velocity U) p)
      (vectorValue ha V) (closedRegion 2) := by
  have hg := speed_smooth.sqrt fun p => (clock_positive p).ne'
  have he : sectionVelocity U = fun p =>
      Real.sqrt (speedSq p) • ((-p.2,p.1) + velocity U p) := by
    funext p
    have dx := (hu p).hasFDerivAt
    have hv : velocity U p = fderiv ℝ U p (-p.2,p.1) := by
      unfold velocity turnD
      rw [dx.fst.fderiv,dx.snd.fderiv]
      rfl
    rw [sectionVelocity,hv,show deform U = id + U from rfl,
      ((hasFDerivAt_id (𝕜 := ℝ) p).add dx).fderiv,add_apply,ContinuousLinearMap.id_apply]
  induction k generalizing b with
  | zero =>
    intro ha
    have hd : ContDiff ℝ ∞ (fun p : XY => Real.sqrt (speedSq p) • (-p.2,p.1)) :=
      hg.smul (contDiff_snd.neg.prodMk contDiff_fst)
    obtain ⟨v,hv⟩ := smooth_disk ha hd.fst
    obtain ⟨w,hw⟩ := smooth_disk ha hd.snd
    refine ⟨(v,w),fun p hp => ?_⟩
    change sectionVelocity U p - Real.sqrt (speedSq p) • velocity U p = _
    simp only [he,smul_add,add_sub_cancel_right]
    exact Prod.ext (hv p hp).symm (hw p hp).symm
  | succ k ih =>
    intro ha
    rw [Nat.cast_succ] at hl
    have h2 : 1 < b+2 := by linarith
    have hlf : b+2+2*k ≤ s := by linarith
    have hp : PlanePair h2 (labelPair k (velocity U)) :=
      ⟨plane_label_order k h2 hlf hf.1,plane_label_order k h2 hlf hf.2⟩
    obtain ⟨u,hu'⟩ := ih (b:=b+2) (by linarith) hlf
    let X := sectionVelocity U
    let Y := fun q => Real.sqrt (speedSq q) • labelPair k (velocity U) q
    have hd : ContDiff ℝ (↑(2*k+2 : ℕ)) (velocity U) :=
      plane_pair_finite hf _ (by push_cast; linarith)
    have hsmooth : ContDiff ℝ (↑(2*k+2 : ℕ)) (fun q => Real.sqrt (speedSq q)) :=
      hg.of_le (by exact_mod_cast
        (show ((2*k+2 : ℕ) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
    have hx : ContDiff ℝ 2 (labelPair k X) := by
      unfold X
      rw [he]
      exact labelPair_c2 k (hsmooth.smul ((contDiff_snd.neg.prodMk contDiff_fst).add hd))
    have hy : ContDiff ℝ 2 Y :=
      (hg.of_le (by simp)).smul (labelPair_c2 k hd)
    obtain ⟨v,hv⟩ := disk_lap_step ha (by linarith) (hx.sub hy) u hu'
    obtain ⟨w,hw⟩ := labelPair_comm_disk ha (by linarith) (by linarith) hg hp
    refine ⟨v+w,fun p h => ?_⟩
    have hadd : vectorValue ha (v+w) p = vectorValue ha v p + vectorValue ha w p := by
      simp [vectorValue,diskValue]
    rw [hadd,← hv h,← hw h,labelPair_step k,labelPair_step k (velocity U)]
    change labelPair 1 (labelPair k X) p -
        Real.sqrt (speedSq p) • labelPair 1 (labelPair k (velocity U)) p =
      labelPair 1 (fun q => labelPair k X q - Y q) p +
        (labelPair 1 Y p - Real.sqrt (speedSq p) • labelPair 1 (labelPair k (velocity U)) p)
    rw [labelPair_sub hx hy,sub_add_sub_cancel]

/-- Commuting the label Laplacians past the clock and angular derivative
leaves a remainder one Sobolev order above the principal term. -/
theorem velocity_power (k : ℕ) (_hk : 1 ≤ k) (hb : 3 < b) (h : MotionOrder (b+2*k) U) :
    let ha : 1 < b+1 := by linarith
    ∃ V : DiskVector ha, EqOn
      (fun p => labelPair k (sectionVelocity U) p -
        Real.sqrt (speedSq p) • velocity (labelPair k U) p)
      (vectorValue ha V) (closedRegion 2) := by
  have hv := angular_order (by linarith [Nat.cast_nonneg (α := ℝ) k]) h
  obtain ⟨_,hf,_⟩ := h
  have hd := plane_pair_finite hf (2*k+1) (by push_cast; linarith)
  rw [← labelPair_velocity k hd]
  exact velocity_power_aux k hb le_rfl hv (hd.differentiable (by simp))

end Dust.Spectral
#print axioms Dust.Spectral.velocity_power
