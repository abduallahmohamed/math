import Ring.OuterPrimitive
import Ring.SoftRadius

noncomputable section
open Dust.Clock Dust.Finite Set Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 800000

def safeR (r : ℝ) := softRad (r,0)
lemma safeR_pos (r : ℝ) : 0 < safeR r := softRad_pos _
lemma safeR_smooth : ContDiff ℝ ∞ safeR :=
  softRad_smooth.comp (contDiff_id.prodMk contDiff_const)
lemma safeR_eq {r : ℝ} (hr : 1/3 ≤ r) : safeR r = r := by
  have he : rad (r,0) = r := by simp [rad,Real.sqrt_sq (show 0 ≤ r by linarith)]
  exact (softRad_eq _ (hr.trans_eq he.symm)).trans he
lemma safeR_le {r : ℝ} (hr : r ∈ Icc (0:ℝ) (1/3)) : safeR r ≤ 1/3 := by
  apply softRad_le
  simpa [rad,Real.sqrt_sq hr.1] using hr.2

def safeP (r : ℝ) := p normalizedWeight (safeR r)
lemma safeP_pos (r : ℝ) : 0 < safeP r := normalizedWeight_spec.1.p_pos (safeR_pos r)
lemma safeP_smooth : ContDiff ℝ ∞ safeP := by
  have h := (normalizedWeight_spec.1.smooth_p normalizedWeight_spec.2.1).comp safeR_smooth
  unfold safeP
  simpa only [Function.comp_def,abs_of_pos (safeR_pos _)] using h

def endWeight (m : ℕ) (r : ℝ) := safeR r ^ m / (safeR r * safeP r)
def slopeWeight (m : ℕ) (r : ℝ) :=
  -((m:ℝ)*(q normalizedWeight (safeR r)-2*safeP r)/safeR r^m) *
    (endWeight m r * m / (safeR r ^ m)^2)

lemma endWeight_smooth (m : ℕ) : ContDiff ℝ ∞ (endWeight m) :=
  (safeR_smooth.pow m).div (safeR_smooth.mul safeP_smooth)
    (fun r => (mul_pos (safeR_pos r) (safeP_pos r)).ne')

lemma slopeWeight_smooth (m : ℕ) : ContDiff ℝ ∞ (slopeWeight m) := by
  have hq : ContDiff ℝ ∞ (fun s => q normalizedWeight (safeR s)) :=
    contDiff_const.mul (normalizedWeight_spec.2.1.comp safeR_smooth)
  exact ((contDiff_const.mul (hq.sub (contDiff_const.mul safeP_smooth))).div
    (safeR_smooth.pow m) (fun r => pow_ne_zero _ (safeR_pos r).ne')).neg.mul
    (((endWeight_smooth m).mul contDiff_const).div ((safeR_smooth.pow m).pow 2)
      (fun r => pow_ne_zero _ (pow_ne_zero _ (safeR_pos r).ne')))

lemma slopeWeight_zero (m : ℕ) (r : ℝ) (hr : r ∈ Icc (0:ℝ) (1/3)) :
    slopeWeight m r = 0 := by
  have hh := normalizedWeight_spec.1
  have hm : safeR r ∈ Icc (0:ℝ) (1/3) := ⟨(safeR_pos r).le,safeR_le hr⟩
  unfold slopeWeight q safeP
  rw [hh.p_core hm.1 hm.2,hh.core _ hm]
  ring

end Dust.Spectral
