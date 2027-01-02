import Ring.OrderBridge
import Ring.GraphOperator

noncomputable section
open Dust.Finite Dust.Clock Set MeasureTheory
namespace Dust.Spectral
variable {a b : ℝ}
set_option maxHeartbeats 600000

theorem lower_force (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    {x : DiskVector ha} {y : DiskVector hb} {d : DiskVector ha}
    {w : XY → ℝ} {U V : XY → Scalar}
    (hx : DiskForceEq ha x (vectorValue ha d) w U V)
    (hy : DiskForceEq hb y (vectorValue hb (lowerVector ha hb h d)) w U V) :
    lowerVector ha hb h x = y := by
  apply DiskForceEq.unique _ hy
  have he : EqOn (vectorValue ha d) (vectorValue hb (lowerVector ha hb h d)) (closedRegion 2) :=
    fun _ hp => (lowerVector_value ha hb h d hp).symm
  filter_upwards [hx.change_extension he] with p hp
  intro hq
  rw [lowerVector_value ha hb h x hq]
  exact hp hq

theorem lower_center (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (v : DiskVector ha) :
    centerShift hb (lowerVector ha hb h v) = centerShift ha v := by
  unfold centerShift
  apply setIntegral_congr_fun (measurableSet_lt (by fun_prop) measurable_const)
  intro x hx
  have hm : x ∈ closedRegion 2 := by
    change x.1^2+x.2^2 < 4 at hx
    change x.1^2+x.2^2 ≤ (2:ℝ)^2
    linarith
  dsimp only
  rw [lowerVector_value ha hb h v hm]

theorem lower_clock (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (v : DiskVector ha) :
    lowerVector ha hb h (clockTimes ha v) = clockTimes hb (lowerVector ha hb h v) := by
  apply vectorValue_ext
  intro x hx
  rw [lowerVector_value _ _ _ _ hx,clockTimes_apply ha _ hx,clockTimes_apply hb _ hx,
    lowerVector_value _ _ _ _ hx]

end Dust.Spectral
