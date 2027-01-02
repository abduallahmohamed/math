import Ring.FirstLift
import Ring.SpinDirection
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

theorem first_output (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) (hab : a = b+1)
    (hb' : 3 < b) (hn : a ≤ 2*n) (hm : b ≤ 2*m) (e : ThinIndex) (U : XY → XY)
    (hf : PlanePair (show 1 < b+2 by linarith) (arcSecond U)) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ z y, ShiftJet ba hn e 1 U z → ShiftJet bb hm e 2 U y →
    RegularRoot bb hm e y → EqOn U (vectorValue hb (positionPart hb y)) (closedRegion 2) →
    CompatibleGravity ba bb h hn hm e (referenceInput ba + changeShape ba (positionPart ha z)) →
    ‖diskMul ha (radiusShift ha (e.val,z))‖ < 1 →
    ‖diskMul hb (radiusShift hb (e.val,y))‖ < 1 →
    ∀ w, LapState hb 1 U w →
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
  have hq := shape_lap bb hY.contDiffAt U hs w hw
  have hG := shape_remainder hX.contDiffAt hY.contDiffAt hc hp (ht.mono fun _ q => q.2.1)
  rw [hq] at hG
  have hA : ‖diskMul ha (pathRadius ba e.val (X 0))‖ < 1 := by
    unfold pathRadius
    rw [h0]
    exact ha'
  have hB : ‖diskMul hb (pathRadius bb e.val (Y 0))‖ < 1 := by
    unfold pathRadius
    rw [h1]
    exact hb₀
  have hS := spin_remainder hX.contDiffAt hY.contDiffAt hp e.val y w
    (congrArg Prod.fst h1) hq hw.1 hA hb₀
  have hD : DifferentiableAt ℝ (physicalGravity bb hm e) (Y 0) := by
    rw [← hp.eq_of_nhds]
    exact hc.2.1.differentiableAt (by simp)
  have hC := ((pathSpin_smooth bb e.val y.2 (Y 0) hB).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).comp 0 hY.contDiffAt
  refine jet_output bb hb' hm e U hf y w Y _ hw he' hD hb₀ hC hg ?_ hS hG
  obtain ⟨k,hk⟩ := hr.2.1.1
  intro x hx
  have hF := force_path bb (e:=e) (t:=y.2) hk hu Y (physicalGravity bb hm e) ht x hx
  have hR := hY.continuous.continuousAt.eventually (pathRadius_near bb e.val (Y 0) hB)
  have hx' := (arc_disk (x:=x) (r:=2) (by norm_num)).mpr hx.le
  filter_upwards [hF,hR,rad_cont.continuousAt.eventually
    (gt_mem_nhds (show rad (0:XY) < 1/2 by norm_num [rad]))] with v hfv hrv hrad
  rw [Function.comp_apply,pathSpin_apply bb e.val y.2 _ hrv x hx',hs v (le_of_lt hrad) x hx']
  exact hfv
end Dust.Spectral
