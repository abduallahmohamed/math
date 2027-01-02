import Ring.PrimitiveFamily
noncomputable section
open Dust.Clock Dust.Finite Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

def radialSlope (m : ℕ) (f : ℝ → ℝ) (s : ℝ) :=
  let w := normalizedWeight
  (m:ℝ)*(q w s-2*p w s)*innerMode w f m s/s^m

theorem annular_formula (ha : 1 < a-1) (hn : a ≤ 2*n) (m : ℕ)
    (X : coreFree ha hn (1-(m:ℤ))) {r : ℝ} (hr : r ∈ Icc (1/3:ℝ) 2) :
    let h : 1 < a := by linarith
    let f := amplitude h X.val.val
    amplitude h (annularCorrection ha hn (1-(m:ℤ)) X).val r =
      r^m / (r*p normalizedWeight r) * (∫ s in (1/3:ℝ)..r, -radialSlope m f s) := by
  intro h f
  let w := normalizedWeight
  have hw := normalizedWeight_spec.1
  have hf : Continuous f := amplitude_cont ha X.val.val
  have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 2) :
      amplitude h (annularCorrection ha hn (1-(m:ℤ)) X).val t =
        t^m / (t*p w t) * ((∫ s in t..2, radialSlope m f s) - moment w f m 2) :=
    (correction_formula ha hn m ht X.val).trans (hw.pair_identity hf m ht.1 ht.2)
  have hz : coreRead h (1-(m:ℤ)) (annularCorrection ha hn (1-(m:ℤ)) X) = 0 := X.property
  rw [coreRead_apply,he _ (by constructor <;> norm_num)] at hz
  have hp : 0 < p w (1/3) := hw.p_pos (by norm_num)
  have hc := (mul_eq_zero.mp hz).resolve_left (by positivity)
  have hi (t u : ℝ) (ht : 0 < t) (hu : t ≤ u) :
      IntervalIntegrable (radialSlope m f) volume t u := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [uIcc_of_le hu] at hs
    have hs' := ht.trans_le hs.1
    have hq : Continuous (q w) := continuous_const.mul hw.cont
    exact (((continuousAt_const.mul (hq.continuousAt.sub
      (continuousAt_const.mul (hw.radial_cont hs')))).mul
      (hw.inner_cont hf m hs')).div (continuousAt_id.pow m)
      (pow_ne_zero _ hs'.ne')).continuousWithinAt
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ (by norm_num) hr.1) (hi _ _ hr' hr.2)
  rw [he _ ⟨hr',hr.2⟩,intervalIntegral.integral_neg]
  congr 1
  linarith

end Dust.Spectral
