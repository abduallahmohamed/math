import Ring.PairForce
noncomputable section
open Dust.Finite Dust.Clock Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b s : ℝ} {f g : XY → ℝ} {F G : XY → XY}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

lemma labelDir_disk_eq (v : XY) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : EqOn f g (closedRegion 2)) :
    EqOn (labelDir v f) (labelDir v g) (closedRegion 2) := by
  intro x hx
  have h := (arc_uniqueDiff x hx).eq (hf x).hasFDerivAt.hasFDerivWithinAt
    ((hg x).hasFDerivAt.hasFDerivWithinAt.congr he (he hx))
  exact DFunLike.congr_fun h v

lemma labelLap_disk_eq (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : EqOn f g (closedRegion 2)) :
    EqOn (labelLap f) (labelLap g) (closedRegion 2) := by
  have h (v : XY) := labelDir_disk_eq v
    ((labelDir_diff (n:=1) v hf).differentiable (by norm_num))
    ((labelDir_diff (n:=1) v hg).differentiable (by norm_num))
    (labelDir_disk_eq v (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) he)
  intro x hx
  exact congrArg₂ (· + ·) (h (1,0) hx) (h (0,1) hx)

lemma labelPair_disk_eq (hf : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 G)
    (he : EqOn F G (closedRegion 2)) :
    EqOn (labelPair 1 F) (labelPair 1 G) (closedRegion 2) := by
  intro x hx
  exact Prod.ext (labelLap_disk_eq hf.fst hg.fst (fun _ h => congrArg Prod.fst (he h)) hx)
    (labelLap_disk_eq hf.snd hg.snd (fun _ h => congrArg Prod.snd (he h)) hx)

lemma labelPair_step (k : ℕ) (U : XY → XY) :
    labelPair (k+1) U = labelPair 1 (labelPair k U) := by
  funext p
  unfold labelPair
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]

lemma disk_lap_step (ha : 1 < a) {hs : 1 < s} (hl : a+2 ≤ s)
    (hf : ContDiff ℝ 2 F) (u : DiskVector hs)
    (he : EqOn F (vectorValue hs u) (closedRegion 2)) :
    ∃ V : DiskVector ha, EqOn (labelPair 1 F) (vectorValue ha V) (closedRegion 2) := by
  have hp : PlanePair hs (vectorValue hs u) :=
    ⟨(realPlane_rep hs u.1.val).plane,(realPlane_rep hs u.2.val).plane⟩
  obtain ⟨v,hv⟩ := lap_restrict 1 ha (by norm_num; linarith) hp
  have hu : ContDiff ℝ 2 (vectorValue hs u) := by
    simpa using vector_finite hs 2 (by push_cast; linarith) u
  exact ⟨v,(labelPair_disk_eq hf hu he).trans hv⟩

private lemma speed_power_aux (k : ℕ) (hk : 1 ≤ k) (hb : 3 < b)
    {hs : 1 < s} (hl : b+2*k ≤ s) (hf : PlanePair hs F) :
    let ha : 1 < b+1 := by linarith
    ∃ V : DiskVector ha, EqOn
      (fun p => labelPair k (fun q => speedSq q • (F q - q)) p - speedSq p • labelPair k F p)
      (vectorValue ha V) (closedRegion 2) := by
  induction k, hk using Nat.le_induction generalizing b with
  | base =>
    have h : 1 < b+2 := by linarith
    norm_num at hl
    exact speed_arc hb (F:=F) ⟨plane_label_order 0 h (by simpa using hl) hf.1,
      plane_label_order 0 h (by simpa using hl) hf.2⟩
  | succ k hk ih =>
    intro ha
    rw [Nat.cast_succ] at hl
    have h2 : 1 < b+2 := by linarith
    have hlf : b+2+2*k ≤ s := by linarith
    have hp : PlanePair h2 (labelPair k F) :=
      ⟨plane_label_order k h2 hlf hf.1,plane_label_order k h2 hlf hf.2⟩
    obtain ⟨u,hu⟩ := ih (b:=b+2) (by linarith) hlf
    let X := fun q => speedSq q • (F q - q)
    let Y := fun q => speedSq q • labelPair k F q
    have hd : ContDiff ℝ (↑(2*k+2 : ℕ)) F :=
      plane_pair_finite hf _ (by push_cast; linarith)
    have hsmooth : ContDiff ℝ (↑(2*k+2 : ℕ)) speedSq :=
      speed_smooth.of_le (by exact_mod_cast
        (show ((2*k+2 : ℕ) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
    have hx : ContDiff ℝ 2 (labelPair k X) :=
      labelPair_c2 k (hsmooth.smul (hd.sub contDiff_id))
    have hy : ContDiff ℝ 2 Y :=
      (speed_smooth.of_le (by simp)).smul (labelPair_c2 k hd)
    obtain ⟨v,hv⟩ := disk_lap_step ha (by linarith) (hx.sub hy) u hu
    obtain ⟨w,hw⟩ := speed_lap hb hp
    refine ⟨v+w,fun p h => ?_⟩
    have he : vectorValue ha (v+w) p = vectorValue ha v p + vectorValue ha w p := by
      simp [vectorValue,diskValue]
    rw [he,← hv h,← hw h,labelPair_step k,labelPair_step k F]
    change labelPair 1 (labelPair k X) p - speedSq p • labelPair 1 (labelPair k F) p =
      labelPair 1 (fun q => labelPair k X q - Y q) p +
        (labelPair 1 Y p - speedSq p • labelPair 1 (labelPair k F) p)
    rw [labelPair_sub hx hy,sub_add_sub_cancel]

theorem speed_power (k : ℕ) (hk : 1 ≤ k) (hb : 3 < b)
    (hf : PlanePair (show 1 < b+2*k by linarith [Nat.cast_nonneg (α := ℝ) k]) F) :
    let ha : 1 < b+1 := by linarith
    ∃ V : DiskVector ha, EqOn
      (fun p => labelPair k (fun q => speedSq q • (F q - q)) p - speedSq p • labelPair k F p)
      (vectorValue ha V) (closedRegion 2) :=
  speed_power_aux k hk hb le_rfl hf

end Dust.Spectral
