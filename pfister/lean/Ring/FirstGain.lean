import Ring.FirstOutput
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a b r : ℝ} {n m : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

theorem first_gain (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) (hab : a = b+1)
    (hb' : 3 < b) (hn : a ≤ 2*n) (hm : b ≤ 2*m) (e : ThinIndex)
    {hr : 1 < r} (hr' : 1 < r-2) (v : motionGraph hr)
    {U : XY → XY} (he : ExtendedMotion hr (vectorValue hr v.val.1) U)
    (hp : MotionOrder (b+2) U) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ z y, AllShift ba hn e z → AllShift bb hm e y →
    EqOn U (vectorValue ha (positionPart ha z)) (closedRegion 2) →
    EqOn U (vectorValue hb (positionPart hb y)) (closedRegion 2) →
    RegularRoot bb hm e y →
    CompatibleGravity ba bb h hn hm e (referenceInput ba + changeShape ba (positionPart ha z)) →
    ‖diskMul ha (radiusShift ha (e.val,z))‖ < 1 →
    ‖diskMul hb (radiusShift hb (e.val,y))‖ < 1 →
    InverseGain ha hb h (fderiv ℝ (thinResidual bb hm e) y) →
    MotionOrder (a+2) U := by
  intro ha hb z y hz hy hU hu hr₀ hc hA hB hg
  obtain ⟨hx,hw⟩ := shift_inputs ba bb hab hn hm e hp z y hz hy hU hu
  apply first_lift hr' v he hb' hg hp
  obtain ⟨_,_,hf⟩ := hp
  exact first_output ba bb h hab hb' hn hm e U hf z y hx hw hr₀ hu hc hA hB
end Dust.Spectral
