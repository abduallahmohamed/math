import Ring.PowerOutput
import Ring.SpeedPower
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

theorem power_gain (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) (hab : a = b+1)
    (hb' : 3 < b) (hn : a ≤ 2*n) (hm : b ≤ 2*m) (e : ThinIndex) (U : XY → XY) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ z y, AllShift ba hn e z → AllShift bb hm e y →
    EqOn U (vectorValue ha (positionPart ha z)) (closedRegion 2) →
    EqOn U (vectorValue hb (positionPart hb y)) (closedRegion 2) →
    RegularRoot bb hm e y →
    CompatibleGravity ba bb h hn hm e (referenceInput ba + changeShape ba (positionPart ha z)) →
    ‖diskMul ha (radiusShift ha (e.val,z))‖ < 1 →
    ‖diskMul hb (radiusShift hb (e.val,y))‖ < 1 →
    LapOutput ha hb h (fderiv ℝ (thinResidual bb hm e) y) U := by
  intro ha hb z y hz hy hu hv hr hc hA hB k hk hp
  obtain ⟨hs,hx,hf⟩ := hp
  have he : a+((2*k-1 : ℕ):ℝ) ≤ b+2*k := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    linarith
  have hX := hz _ hs (2*k-1) he U hx hu
  have hY := hy _ hs (2*k) (by push_cast; exact le_rfl) U hx hv
  exact power_output k hk ba bb h hab hn hm e U (speed_power k hk hb' hf) z y hX hY hr hv hc hA hB
end Dust.Spectral
