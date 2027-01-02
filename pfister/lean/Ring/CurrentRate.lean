import Ring.CurrentTrace
import Ring.TubeJacobian
import Ring.LapTrace
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

def fieldRate (δ ε : ℝ) (W : XY → XY) (f : Dust.Fields) (a : XY) :=
  let u := f.u (atMeridian ε W a)
  u 2 / (u 0 * δ * radiusAt ε W a)

lemma rad_small {a : XY} (ha : rad a ≤ 1) : a ∈ closedRegion 2 := by
  change a.1^2 + a.2^2 ≤ 2^2
  linarith [(sqrt_le_iff.mp ha).2]

lemma ChartFields.future_base (h : ChartFields δ ε t W V H f) {a : XY} (ha : rad a ≤ 1) :
    0 < f.u (atMeridian ε W a) 0 := by
  rw [h.velocity a ha]
  exact (h.matter.1.2.2.2.2.2 a (rad_small ha)).1

theorem ChartFields.rate_diff (h : ChartFields δ ε t W V H f)
    (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hc : CurrentRegular f) {a : XY} (ha : rad a ≤ 1) :
    DifferentiableAt ℝ (fieldRate δ ε W f) a := by
  have hx : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw.smooth
  have hm : ContDiff ℝ ∞ (atMeridian ε W) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [atMeridian] <;> fun_prop
  have hu (i : Index) := ((hc.velocity i).comp hm).differentiable (by simp) a
  have hr : DifferentiableAt ℝ (radiusAt ε W) a := by
    unfold radiusAt
    exact (differentiableAt_const _).add ((differentiableAt_const _).mul (hx.differentiable (by simp) a).fst)
  have hp : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
  have den := ((hu 0).mul_const δ).mul hr
  have hn : ((fun y => f.u (atMeridian ε W y) 0 * δ) * radiusAt ε W) a ≠ 0 :=
    (mul_pos (mul_pos (h.future_base ha) hd) hp).ne'
  unfold fieldRate
  simp only [div_eq_mul_inv]
  exact (hu 2).mul (den.inv hn)

theorem ChartFields.rate_eq (h : ChartFields δ ε t W V H f)
    (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    {a : XY} (ha : rad a ≤ 1) :
    fieldRate δ ε W f a = rateAt δ (radiusAt ε W a) (√(t/ε)) (V a) (H a) := by
  have hp : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
  have hu := h.future_base ha
  unfold fieldRate
  dsimp only
  rw [div_eq_iff (mul_pos (mul_pos hu hd) hp).ne',h.velocity a ha]
  simp [fourVelocity,RelMotion.velocity]
  ring

lemma base_spin (ε : ℝ) (W : XY → XY) (p : Space) :
    tubeMap ε W p = spin (p 2) (atMeridian ε W (p 0,p 1)) := by
  ext i
  fin_cases i <;> simp [tubeMap,atMeridian,radiusAt,spin,rotation,xy,cylinder,mul_comm]
end Dust.Spectral
