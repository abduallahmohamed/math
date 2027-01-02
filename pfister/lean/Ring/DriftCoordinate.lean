import Ring.RadiusDivision

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {k : NNReal}
set_option maxHeartbeats 1400000

abbrev Shape := ℝ × Pair

def radiusTerm (hr : 1 < r-1) (q : Shape) :=
  q.1 • ((radius_exists hr).choose + (down r q.2).1)

def radiusOp (hr : 1 < r-1) (q : Shape) := strongMul hr (radiusTerm hr q)

def numerator (hr : 1 < r-1) (q : Shape) :=
  let t := (taper_exists hr).choose
  q.1 • (t + strongMul hr t (jacExcess hr q.2))

def driftCoord (hr : 1 < r-1) (q : Shape) := divide (radiusOp hr q) (numerator hr q)

theorem radius_smooth (hr : 1 < r-1) : ContDiff ℝ ∞ (radiusOp hr) := by
  unfold radiusOp radiusTerm
  fun_prop

theorem numerator_smooth (hr : 1 < r-1) : ContDiff ℝ ∞ (numerator hr) := by
  have hj := jac_smooth hr
  unfold numerator
  fun_prop

theorem drift_smooth_at (hr : 1 < r-1) (q : Shape) (h : ‖radiusOp hr q‖ < 1) :
    ContDiffAt ℝ ∞ (driftCoord hr) q :=
  (divide_smooth_at h (numerator hr q)).comp (f := fun x => (radiusOp hr x,numerator hr x)) q
    ((radius_smooth hr).prodMk (numerator_smooth hr)).contDiffAt

theorem drift_zero (hr : 1 < r-1) (x : Pair) : driftCoord hr (0,x) = 0 := by
  simp [driftCoord,numerator,divide]

theorem drift_value {hr : 1 < r-1} {q : Shape} (h : SmallChange u k)
    (H : ChartInputs hr u q.2) (hz : ‖radiusOp hr q‖ < 1) (p : Plane) :
    sobolevEmbed hr (driftCoord hr q) p = (driftCoeff u q.1 (xy p) : ℂ) := by
  rw [driftCoord,radiusOp,divide_value hr _ _ hz]
  have hj := jac_value h H p
  simp only [numerator,radiusTerm,map_smul,smul_apply,Complex.real_smul,map_add,add_apply,
    strongMul_apply,(taper_exists hr).choose_spec,H.f,
    driftCoeff,(radius_exists hr).choose_spec]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,← hj]
  by_cases ht : taper (xy p) = 0
  · simp [ht]
  rw [mask_one ht]
  simp only [radialWeight,deform,Prod.fst_add,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,one_mul]
  ring

end Dust.Spectral
