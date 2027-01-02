import Ring.ModeShell
import Ring.ModeKernel

noncomputable section
open Set Real MeasureTheory Dust.Finite
open scoped NNReal
namespace Dust.Clock

/-- Complex representation of one reflection-symmetric angular frequency on the disk. -/
def IsMode (Z : XY → ℂ) (f : ℝ → ℝ) (k : ℤ) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) 2, ∀ θ : ℝ, Z (s*cos θ,s*sin θ) = (f s:ℂ)*circleMap 0 1 θ ^ k

variable {w f : ℝ → ℝ} {Z : XY → ℂ} {K : ℝ≥0} {r : ℝ} {k : ℤ}

lemma IsMode.axis (hm : IsMode Z f k) (hr : r ∈ Ioc (0:ℝ) 2) : Z (r,0) = f r := by
  simpa [circleMap] using hm r hr 0

theorem Profile.mode_polar (h : Profile w) (hm : IsMode Z f k)
    (hz : LipschitzWith K Z) (hr : r ∈ Ioc (0:ℝ) 2) :
    (∫ y, modeKernel w Z r y) = ∫ s in Ioc (0:ℝ) 2, modeShell w f k r s := by
  rw [shell_polar (h.mode_integrable hz hr.1 hr.2),← Ioi_inter_Iic,← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : 0 < s := hs
  have hh (θ : ℝ) : rad (s*cos θ,s*sin θ) = s := by
    simp only [rad,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sqrt_sq hs'.le]
  by_cases ht : s ≤ 2
  · rw [indicator_of_mem (mem_Iic.mpr ht)]
    have he (θ : ℝ) : asC (s*cos θ,s*sin θ) = (s:ℂ)*circleMap 0 1 θ := by
      have he' : asC (s*cos θ,s*sin θ) = circleMap 0 s θ :=
        Complex.ext (circleMap_zero_re s θ).symm (circleMap_zero_im s θ).symm
      simp [he',circleMap]
    simp only [modeKernel,modeShell,hh,he,hm s ⟨hs',ht⟩,hm.axis hr]
  · rw [indicator_of_notMem (show s ∉ Iic (2:ℝ) from ht)]
    simp [modeKernel,hh,h.vacuum s (by linarith)]

theorem Profile.gravity_low (h : Profile w) (hf : Continuous f) (n : ℕ)
    (hm : IsMode Z f (1-(n:ℤ))) (hz : LipschitzWith K Z) (hr : r ∈ Ioc (0:ℝ) 2) :
    (∫ y, modeKernel w Z r y) = ((p w r*(innerMode w f n r - f r):ℝ):ℂ) :=
  (h.mode_polar hm hz hr).trans (h.shell_low hf n hr.1 hr.2)

theorem Profile.gravity_high (h : Profile w) (hf : Continuous f) (n : ℕ)
    (hm : IsMode Z f (1+(n:ℤ))) (hz : LipschitzWith K Z) (hr : r ∈ Ioc (0:ℝ) 2) :
    (∫ y, modeKernel w Z r y) = ((p w r*(outerMode w f n r - f r):ℝ):ℂ) :=
  (h.mode_polar hm hz hr).trans (h.shell_high hf n hr.1 hr.2)

end Dust.Clock
