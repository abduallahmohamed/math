import Ring.PairBalance
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

def SpeedBound (b : ℝ) (k : ℕ) (U : XY → XY) (ha : 1 < b+1) : Prop :=
  ∃ V : DiskVector ha, EqOn
    (fun p => labelPair k (fun q => speedSq q • (arcSecond U q - q)) p -
      speedSq p • labelPair k (arcSecond U) p) (vectorValue ha V) (closedRegion 2)

theorem power_estimate (k : ℕ) (bb : 1 < b-1) (hm : b ≤ 2*m) (e : ThinIndex)
    (U : XY → XY) (hf : SpeedBound b k U (by linarith)) :
    let hb : 1 < b := by linarith
    let ha : 1 < b+1 := by linarith
    let h : b ≤ b+1 := by linarith
    let G := physicalGravity bb hm e
    ∀ (z w : motionGraph hb × ℝ) (Y : XY → DiskInput bb) (S : XY → DiskVector hb),
    LapState hb k U w →
    Y 0 = referenceInput bb + changeShape bb (positionPart hb z) →
    DifferentiableAt ℝ G (Y 0) →
    ‖diskMul hb (radiusShift hb (e.val,z))‖ < 1 →
    ContDiffAt ℝ (↑(2*k : ℕ)) S 0 → ContDiffAt ℝ (↑(2*k : ℕ)) (G ∘ Y) 0 →
    (∀ x, rad x < 2 → ∀ᶠ v in 𝓝 (0:XY),
      vectorValue hb (diskResult hb (G (Y v))) x = vectorValue hb (S v) x -
        speedSq (x+v) • (arcSecond U (x+v) - (x+v))) →
    pairJet k S - fderiv ℝ (cubicSpin hb) (e.val,z) (0,w) ∈ range (lowerVector ha hb h) →
    pairJet k (G ∘ Y) - fderiv ℝ G (Y 0) (changeShape bb (positionPart hb w)) ∈
      range (lowerField ha hb h) →
    diskResult hb (fderiv ℝ (thinResidual bb hm e) z w).1 ∈ range (lowerVector ha hb h) := by
  intro hb ha h G z w Y S hw h0 hd hr hs hg he hS hG
  obtain ⟨V,hV⟩ := hf
  have hc := clock_power k h bb hw hs hg he V hV
  rw [h0] at hd hG
  rw [residual_shape bb hm e z w hd hr]
  exact combine_lifts (lowerVector ha hb h) ⟨V,hc.symm⟩ hS hG
theorem power_output (k : ℕ) (hk : 1 ≤ k) (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) (hab : a = b+1)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) (e : ThinIndex) (U : XY → XY)
    (hf : SpeedBound b k U (by linarith)) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ z y, ShiftJet ba hn e (2*k-1) U z → ShiftJet bb hm e (2*k) U y →
    RegularRoot bb hm e y → EqOn U (vectorValue hb (positionPart hb y)) (closedRegion 2) →
    CompatibleGravity ba bb h hn hm e (referenceInput ba + changeShape ba (positionPart ha z)) →
    ‖diskMul ha (radiusShift ha (e.val,z))‖ < 1 →
    ‖diskMul hb (radiusShift hb (e.val,y))‖ < 1 →
    ∀ w, LapState hb k U w →
    diskResult hb (fderiv ℝ (thinResidual bb hm e) y w).1 ∈ range (lowerVector ha hb h) := by
  subst a
  intro ha hb z y hz hy hr hu hc ha' hb₀ w hw
  obtain ⟨X,hX,h0,_,hv,hd⟩ := hz
  obtain ⟨Y,hY,h1,hg,hs,ht⟩ := hy
  have hp := lower_shift_path ba bb h U X Y hv hs (hd.mono fun _ q => q.2.1)
    (ht.mono fun _ q => q.2.1)
  have he : X 0 = referenceInput ba + changeShape ba (positionPart ha z) := by
    change diskArgs ba (X 0) = diskArgs ba (referenceInput ba + changeShape ba (positionPart ha z))
    rw [h0]
    exact Prod.ext (zero_add _).symm (add_zero _).symm
  have he' : Y 0 = referenceInput bb + changeShape bb (positionPart hb y) := by
    change diskArgs bb (Y 0) = diskArgs bb (referenceInput bb + changeShape bb (positionPart hb y))
    rw [h1]
    exact Prod.ext (zero_add _).symm (add_zero _).symm
  rw [← he] at hc
  have hq := shape_power k hk bb hY.contDiffAt U hs w hw
  have hG := shape_pair k hk hX.contDiffAt hY.contDiffAt hc hp (ht.mono fun _ q => q.2.1)
  rw [hq] at hG
  have hA : ‖diskMul ha (pathRadius ba e.val (X 0))‖ < 1 := by
    unfold pathRadius
    rw [h0]
    exact ha'
  have hB : ‖diskMul hb (pathRadius bb e.val (Y 0))‖ < 1 := by
    unfold pathRadius
    rw [h1]
    exact hb₀
  have hS := spin_pair_lift k hk hX.contDiffAt hY.contDiffAt hp e.val y w
    (congrArg Prod.fst h1) hq hw.1 hA hb₀
  have hD : DifferentiableAt ℝ (physicalGravity bb hm e) (Y 0) := by
    rw [← hp.eq_of_nhds]
    exact hc.2.1.differentiableAt (by simp)
  have hC := ((pathSpin_smooth bb e.val y.2 (Y 0) hB).of_le
    (show ((2*k : ℕ) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp 0 hY.contDiffAt
  refine power_estimate k bb hm e U hf y w Y _ hw he' hD hb₀ hC hg ?_ hS hG
  obtain ⟨c,hc₀⟩ := hr.2.1.1
  intro x hx
  have hF := force_path bb (e:=e) (t:=y.2) hc₀ hu Y (physicalGravity bb hm e) ht x hx
  have hR := hY.continuous.continuousAt.eventually (pathRadius_near bb e.val (Y 0) hB)
  have hx' := (arc_disk (x:=x) (r:=2) (by norm_num)).mpr hx.le
  filter_upwards [hF,hR,rad_cont.continuousAt.eventually
    (gt_mem_nhds (show rad (0:XY) < 1/2 by norm_num [rad]))] with v hfv hrv hrad
  rw [Function.comp_apply,pathSpin_apply bb e.val y.2 _ hrv x hx',hs v (le_of_lt hrad) x hx']
  exact hfv
end Dust.Spectral
