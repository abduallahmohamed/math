import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Real MeasureTheory
namespace Dust.Clock

structure Profile (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  mono : AntitoneOn w (Ici 0)
  core : ∀ r ∈ Icc 0 (1/3), w r = w 0
  pos : ∀ r ∈ Ico 0 1, 0 < w r
  vacuum : ∀ r, 1 ≤ r → w r = 0

def mass (w : ℝ → ℝ) (r : ℝ) := 2*π*(∫ s in (0:ℝ)..r, w s*s)
def q (w : ℝ → ℝ) (r : ℝ) := 2*π*w r
def p (w : ℝ → ℝ) (r : ℝ) := if r = 0 then π*w 0 else mass w r / r^2
def alpha (w : ℝ → ℝ) (r : ℝ) := q w r / p w r

namespace Profile
variable {w : ℝ → ℝ} (h : Profile w) {r : ℝ}
include h

theorem nonneg (hr : 0 ≤ r) : 0 ≤ w r := by
  rcases lt_or_ge r 1 with hr' | hr'
  · exact (h.pos r ⟨hr,hr'⟩).le
  · exact (h.vacuum r hr').ge

theorem mass_deriv (r : ℝ) : HasDerivAt (mass w) (r * q w r) r := by
  have hc : Continuous (fun s => w s*s) := h.cont.mul continuous_id
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert hi.const_mul (2*π) using 1
  · rfl
  unfold q
  ring

theorem mass_pos (hr : 0 < r) : 0 < mass w r := by
  refine mul_pos (by positivity) (intervalIntegral.integral_pos hr
    (h.cont.mul continuous_id).continuousOn
    (fun x hx => mul_nonneg (h.nonneg hx.1.le) hx.1.le) ?_)
  have hmin : 0 < min r (1/2) := by positivity
  exact ⟨_, ⟨hmin.le,min_le_left r (1/2)⟩,
    mul_pos (h.pos _ ⟨hmin.le,lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩) hmin⟩

theorem p_pos (hr : 0 < r) : 0 < p w r := by
  rw [p, ite_eq_right hr.ne']
  exact div_pos (h.mass_pos hr) (sq_pos_of_pos hr)

theorem alpha_mass (hr : 0 < r) : alpha w r * mass w r = r^2 * q w r := by
  have hm := h.mass_pos hr
  rw [alpha,p,ite_eq_right hr.ne']
  field_simp

theorem mass_lower (hr : 0 < r) : π*w r*r^2 ≤ mass w r := by
  have cmp := intervalIntegral.integral_mono_on (μ := volume) hr.le
    ((continuous_const (y := w r)).mul continuous_id |>.intervalIntegrable 0 r)
    ((h.cont.mul continuous_id).intervalIntegrable 0 r)
    (fun x hx => mul_le_mul_of_nonneg_right (h.mono hx.1 hr.le hx.2) hx.1)
  change (∫ s in (0:ℝ)..r, w r*s) ≤ ∫ s in (0:ℝ)..r, w s*s at cmp
  rw [intervalIntegral.integral_const_mul,integral_id] at cmp
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left cmp pi_pos.le]

theorem alpha_mem (hr : 0 < r) : alpha w r ∈ Icc 0 2 := by
  refine ⟨div_nonneg (mul_nonneg (by positivity) (h.nonneg hr.le)) (h.p_pos hr).le, ?_⟩
  apply (mul_le_mul_iff_left₀ (h.mass_pos hr)).mp
  rw [h.alpha_mass hr,q]
  linarith only [h.mass_lower hr]

theorem mass_core (hr : 0 < r) (hsmall : r ≤ 1/3) : mass w r = π*w 0*r^2 := by
  have eq : EqOn (fun s => w s*s) (fun s => w 0*s) (uIcc 0 r) := by
    rw [uIcc_of_le hr.le]
    intro s hs
    simp only [h.core s ⟨hs.1,hs.2.trans hsmall⟩]
  rw [mass, intervalIntegral.integral_congr eq,intervalIntegral.integral_const_mul,integral_id]
  ring

theorem p_core (hr : 0 ≤ r) (hsmall : r ≤ 1/3) : p w r = π*w 0 := by
  rcases hr.eq_or_lt with he | he
  · simp [p,← he]
  rw [p,ite_eq_right he.ne',h.mass_core he hsmall]
  field_simp

theorem alpha_core (hr : 0 < r) (hsmall : r ≤ 1/3) : alpha w r = 2 := by
  rw [alpha,div_eq_iff (h.p_pos hr).ne',h.p_core hr.le hsmall,q,h.core r ⟨hr.le,hsmall⟩]
  ring

theorem alpha_vacuum (hlarge : 1 ≤ r) : alpha w r = 0 := by
  simp [alpha,q,h.vacuum r hlarge]

theorem mass_mono : MonotoneOn (mass w) (Ici 0) := by
  intro a ha b _ hab
  have hc : Continuous (fun s => w s*s) := h.cont.mul continuous_id
  have h0 : 0 ≤ ∫ s in a..b, w s*s := intervalIntegral.integral_nonneg hab
    (fun _ hs => mul_nonneg (h.nonneg (le_trans ha hs.1)) (le_trans ha hs.1))
  unfold mass
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)]
  exact le_add_of_nonneg_right h0

theorem clock_lower (hr : r ∈ Icc 0 2) : π*w 0 / 36 ≤ p w r := by
  have h0 := h.pos 0 (by constructor <;> norm_num)
  rcases le_or_gt r (1/3) with hs | hs
  · rw [h.p_core hr.1 hs]
    linarith [mul_pos pi_pos h0]
  have hr' : 0 < r := lt_trans (by norm_num) hs
  have hm := h.mass_mono (show (1:ℝ)/3 ∈ Ici 0 by norm_num)
    (show r ∈ Ici 0 from hr.1) hs.le
  rw [h.mass_core (by norm_num) le_rfl] at hm
  rw [p,ite_eq_right hr'.ne',le_div_iff₀ (sq_pos_of_pos hr')]
  have hb : r^2 ≤ 2^2 := by have := hr.2; gcongr
  linarith only [hm, mul_le_mul_of_nonneg_left hb (mul_pos pi_pos h0).le]

end Profile
end Dust.Clock
#print axioms Dust.Clock.Profile.alpha_mem
#print axioms Dust.Clock.Profile.alpha_core
#print axioms Dust.Clock.Profile.alpha_vacuum
#print axioms Dust.Clock.Profile.clock_lower
