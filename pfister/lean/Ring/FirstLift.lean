import Ring.JetOutput
import Ring.RadiusBranch
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a b r : ℝ} {n m : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem first_lift {hr : 1 < r} (hr' : 1 < r-2) (z : motionGraph hr)
    {U : XY → XY} (he : ExtendedMotion hr (vectorValue hr z.val.1) U)
    {ha : 1 < a} {hb : 1 < b} {l : b ≤ a} (hb' : 3 < b)
    {D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)}
    (hg : InverseGain ha hb l D) (hp : MotionOrder (b+2) U)
    (hy : ∀ w, LapState hb 1 U w → diskResult hb (D w).1 ∈ range (lowerVector ha hb l)) :
    MotionOrder (a+2) U := by
  obtain ⟨hs,hx,hq⟩ := hp
  obtain ⟨w,hw,_⟩ := lap_state (b:=b) 1 hr' z he hx hq (by linarith) (by norm_num)
  have ht := lap_state_gain 1 z he hx hq (by norm_num; linarith) hg w hw (hy w hw)
  have hh : MotionOrder (a+2*(↑(1:ℕ):ℝ)) U := ⟨by norm_num; linarith, ht⟩
  simpa using hh

theorem shift_inputs (ba : 1 < a-1) (bb : 1 < b-1) (hab : a = b+1)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) (e : ThinIndex) {U : XY → XY}
    (hp : MotionOrder (b+2) U) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ z w, AllShift ba hn e z → AllShift bb hm e w →
    EqOn U (vectorValue ha (positionPart ha z)) (closedRegion 2) →
    EqOn U (vectorValue hb (positionPart hb w)) (closedRegion 2) →
    ShiftJet ba hn e 1 U z ∧ ShiftJet bb hm e 2 U w := by
  intro ha hb z w hz hw hu hv
  obtain ⟨hs,hx,_⟩ := hp
  exact ⟨hz _ hs 1 (by push_cast; linarith) U hx hu,hw _ hs 2 (by norm_num) U hx hv⟩
end Dust.Spectral
