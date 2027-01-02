import Ring.CircleTurn
import Ring.DiskRigidity

noncomputable section
open Dust.Finite MeasureTheory Real Set
namespace Dust.Clock
variable {Z : XY → ℂ} {f : ℝ → ℝ} {k : ℤ} {r : ℝ}

lemma turn_polar (θ s φ : ℝ) :
    turnXY θ (s*cos φ,s*sin φ) = (s*cos (θ+φ),s*sin (θ+φ)) := by
  ext <;> simp [turnXY,cos_add,sin_add] <;> ring

lemma unit_add (θ φ : ℝ) :
    circleMap 0 1 (θ+φ) = circleMap 0 1 θ * circleMap 0 1 φ := by
  simp [circleMap,add_mul,Complex.exp_add]

lemma IsMode.turn (hm : IsMode Z f k) (θ : ℝ) {x : XY} (hx : x ≠ 0)
    (hs : x ∈ closedRegion 2) :
    Z (turnXY θ x) = circleMap 0 1 θ ^ k * Z x := by
  let s := ‖asC x‖
  let φ := (asC x).arg
  have he : (s*cos φ,s*sin φ) = x :=
    Prod.ext (Complex.norm_mul_cos_arg (asC x)) (Complex.norm_mul_sin_arg (asC x))
  have hr : s ∈ Ioc (0:ℝ) 2 := by
    refine ⟨norm_pos_iff.mpr (asC_ne hx),?_⟩
    unfold s
    rw [asC_norm,rad]
    exact sqrt_le_iff.mpr ⟨by norm_num,hs⟩
  rw [← he,turn_polar,hm s hr,hm s hr,unit_add,mul_zpow]
  ring

lemma axis_mem (hr : r ∈ Ioc (0:ℝ) 2) : (r,0) ∈ closedRegion 2 := by
  change r^2+(0:ℝ)^2 ≤ (2:ℝ)^2
  nlinarith [hr.1,hr.2]

lemma turned_mem (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) : turnXY θ (r,0) ∈ closedRegion 2 := by
  change (r*cos θ-0*sin θ)^2+(r*sin θ+0*cos θ)^2 ≤ (2:ℝ)^2
  simp only [zero_mul,sub_zero,add_zero,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  nlinarith [hr.1,hr.2]

def turnInput (θ : ℝ) (Z : XY → ℂ) (y : XY) :=
  (circleMap 0 1 θ)⁻¹ * Z (turnXY θ y)

theorem IsMode.turn_integral (hm : IsMode Z f k) (θ : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) :
    (circleMap 0 1 θ)⁻¹ * (∫ y, modeKernel normalizedWeight (turnInput θ Z) r y) =
      circleMap 0 1 θ ^ (k-2) * ∫ y, modeKernel normalizedWeight Z r y := by
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0:XY)] with y hy
  have hn : circleMap 0 1 θ ≠ 0 := by simp
  by_cases hs : y ∈ closedRegion 2
  · have hr' : (r,(0:ℝ)) ≠ 0 := fun he => hr.1.ne' (congrArg Prod.fst he)
    unfold modeKernel turnInput
    rw [hm.turn θ hy hs,hm.turn θ hr' (axis_mem hr),zpow_sub₀ hn]
    norm_num
    ring
  · have hw : 1 ≤ rad y := by
      change ¬ y.1^2+y.2^2 ≤ (2:ℝ)^2 at hs
      exact le_sqrt_of_sq_le (by linarith)
    simp [modeKernel,normalizedWeight_spec.1.vacuum _ hw]

end Dust.Clock
