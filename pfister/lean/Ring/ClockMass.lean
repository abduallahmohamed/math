import Ring.CoreProfile
import Ring.PhysicalEnvelope

noncomputable section
open MeasureTheory Real Set Dust.Finite
namespace Dust.Clock

/-- The clock profile has no mass beyond the rim. The omitted pole has zero area. -/
theorem Profile.disk_mass {w : ℝ → ℝ} (h : Profile w) :
    (∫ x : XY, w (Real.sqrt (x.1^2+x.2^2))) = mass w 1 := by
  let D : Scalar := fun x z => w (√(x^2+z^2))
  have hc : Continuous (Function.uncurry D) :=
    h.cont.comp (show Continuous (fun p : XY => √(p.1^2+p.2^2)) by fun_prop)
  have off : ∀ᵐ p ∂volume, p ∉ puncture 1 → Function.uncurry D p = 0 := by
    filter_upwards [Measure.ae_ne volume (0 : XY)] with p hp
    intro hout
    have hd : 0 < p.1^2+p.2^2 := by
      by_contra! hh
      exact hp (Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.2])
        (show p.2 = 0 by nlinarith [sq_nonneg p.1]))
    exact h.vacuum _ (Real.le_sqrt zero_le_one hd.le |>.mpr
      (le_of_not_ge fun hle => hout ⟨hd,hle⟩))
  have he (r : ℝ) (hr : r ∈ Ioc 0 1) (t : ℝ) : bulk D r t = w r * r := by
    unfold bulk polarVal D
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sqrt_sq hr.1.le,mul_comm]
  have hb (r : ℝ) (hr : r ∈ Ioc 0 1) (t : ℝ) : ‖bulk D r t‖ ≤ w 0 := by
    rw [he r hr t,Real.norm_of_nonneg (mul_nonneg (h.nonneg hr.1.le) hr.1.le)]
    exact (mul_le_of_le_one_right (h.nonneg hr.1.le) hr.2).trans (h.mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.1.le) hr.1.le)
  change (∫ p, Function.uncurry D p) = _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero off,
    cartesian_integral zero_lt_one (h.nonneg le_rfl) hc.continuousOn hb,
    mass,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [he r hr, setIntegral_const, volume_real_Ioc, sub_zero,
    max_eq_left (by positivity : 0 ≤ 2*π), smul_eq_mul]

end Dust.Clock
#print axioms Dust.Clock.Profile.disk_mass
