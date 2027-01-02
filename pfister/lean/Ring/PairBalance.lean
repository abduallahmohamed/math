import Ring.PairForce
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {b a : ℝ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

lemma pair_difference (k : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : XY → E} {Y : XY → F}
    (hx : ContDiffAt ℝ (↑(2*k : ℕ)) X 0) (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0)
    (P : E →L[ℝ] XY) (Q : F →L[ℝ] XY) (T : XY → XY) (x : XY)
    (he : ∀ᶠ v in 𝓝 (0:XY), Q (Y v) = P (X v) - T (x+v)) :
    P (pairJet k X) - Q (pairJet k Y) = labelPair k T x := by
  let L := ContinuousLinearMap.fst ℝ E F
  let R := ContinuousLinearMap.snd ℝ E F
  have hc := hx.prodMk hy
  have ht := pairJet_at k hc (P.comp L - Q.comp R) T x (he.mono fun v hv => by
    change P (X v) - Q (Y v) = _
    rw [hv,sub_sub_cancel])
  change P (L _) - Q (R _) = _ at ht
  rw [pairJet_lower L k hc (EventuallyEq.refl _ _),pairJet_lower R k hc (EventuallyEq.refl _ _)] at ht
  exact ht

theorem clock_power (k : ℕ) {ha : 1 < a} {hb : 1 < b} (h : b ≤ a) (bb : 1 < b-1)
    {U : XY → XY} {w : motionGraph hb × ℝ} (hw : LapState hb k U w)
    {S : XY → DiskVector hb} {G : XY → DiskOutput hb}
    (hs : ContDiffAt ℝ (↑(2*k : ℕ)) S 0) (hg : ContDiffAt ℝ (↑(2*k : ℕ)) G 0)
    (he : ∀ x, rad x < 2 → ∀ᶠ v in 𝓝 (0:XY),
      vectorValue hb (diskResult hb (G v)) x = vectorValue hb (S v) x -
        speedSq (x+v) • (arcSecond U (x+v) - (x+v)))
    (V : DiskVector ha)
    (hv : EqOn (fun p => labelPair k (fun q => speedSq q • (arcSecond U q - q)) p -
      speedSq p • labelPair k (arcSecond U) p) (vectorValue ha V) (closedRegion 2)) :
    pairJet k S - diskResult hb (pairJet k G) - clockTimes hb w.1.val.2 = lowerVector ha hb h V := by
  have hc (v : DiskVector hb) : Continuous (vectorValue hb v) :=
    (shape_c1 (lift_shape bb (v,diskDensity bb))).continuous
  apply vectorValue_ext
  apply closed_disk_eq (hc _) (hc _)
  intro x hx
  have hd := (arc_disk (x:=x) (r:=2) (by norm_num)).mpr hx.le
  have ht := pair_difference k hs hg (vectorAtPoint hb x) (fieldAtPoint hb x)
    (fun q => speedSq q • (arcSecond U q - q)) x (he x hx)
  rw [lowerVector_value ha hb h _ hd,← hv hd]
  change vectorAtPoint hb x (_ - _ - _) = _
  rw [map_sub,map_sub]
  change vectorAtPoint hb x (pairJet k S) - fieldAtPoint hb x (pairJet k G) -
    vectorValue hb (clockTimes hb w.1.val.2) x = _
  rw [ht,clockTimes_apply hb _ hd,← hw.2.2 hd]

lemma pathDir_constant (v c : XY) : pathDir v (fun _ => c) = fun _ => 0 := by
  funext x
  simp [pathDir]

lemma pair_zero (k : ℕ) : pairJet k (fun _ : XY => (0:XY)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pairJet,pathDir_constant,ih,add_zero]

lemma pair_id (k : ℕ) (hk : 1 ≤ k) :
    pairJet k (⇑(ContinuousLinearMap.id ℝ XY)) = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have ht (v : XY) : pathDir v (⇑(ContinuousLinearMap.id ℝ XY)) = fun _ => v := by
      funext x
      rw [pathDir,ContinuousLinearMap.fderiv]
      rfl
    simp only [pairJet,ht]
    simp only [pathDir_constant,pair_zero,add_zero]

lemma placement_power (k : ℕ) (hk : 1 ≤ k) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : XY → E} (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0) (P : E →L[ℝ] XY)
    (U : XY → XY) (x : XY) (he : ∀ᶠ v in 𝓝 (0:XY), x + P (Y v) = x+v+U (x+v)) :
    P (pairJet k Y) = labelPair k U x := by
  let I := ContinuousLinearMap.id ℝ XY
  have ht := pair_difference k hy I.contDiff.contDiffAt P I U x (he.mono fun v hv => by
    change v = P (Y v) - U (x+v)
    rw [add_assoc] at hv
    rw [add_left_cancel hv,add_sub_cancel_right])
  rw [pair_id k hk,map_zero,sub_zero] at ht
  exact ht

theorem shape_power (k : ℕ) (hk : 1 ≤ k) (bb : 1 < b-1) {Y : XY → DiskInput bb} (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0)
    (U : XY → XY) :
    let h : 1 < b := by linarith
    (∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue h (diskArgs bb (Y v)).1) x = deform U (x+v)) →
    ∀ w, LapState h k U w → (diskArgs bb (pairJet k Y)).1 = positionPart h w := by
  intro h hv w hw
  apply vectorValue_ext
  intro x hx
  exact (placement_power k hk hy (shapeAtPoint bb x) U x
    ((rad_cont.continuousAt.eventually (gt_mem_nhds (show rad (0:XY) < 1/2 by norm_num [rad]))).mono
      fun v hh => hv v (le_of_lt hh) x hx)).trans (hw.2.1 hx)
end Dust.Spectral
