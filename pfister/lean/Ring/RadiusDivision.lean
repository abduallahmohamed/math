import Ring.SmoothCoord
import Ring.RadiusMask
import Ring.Divide
import Ring.ChartInputs

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral
variable {s : ℝ}
set_option maxHeartbeats 1000000

theorem taper_exists (hs : 1 < s) :
    ∃ a : Coeff, ∀ p, sobolevEmbed hs a p = (taper (xy p) : ℂ) := by
  apply smooth_coord hs
  · exact Complex.ofRealCLM.contDiff.comp (taper_smooth.comp xy.contDiff)
  · exact taper_compact.comp_left (g := Complex.ofReal) (by simp)

theorem radius_exists (hs : 1 < s) :
    ∃ a : Coeff, ∀ p, sobolevEmbed hs a p = ((mask p * (xy p).1 : ℝ) : ℂ) := by
  apply smooth_coord hs
  · exact Complex.ofRealCLM.contDiff.comp (mask_smooth.mul xy.contDiff.fst)
  · exact (mask_compact.mul_right (f' := fun p => (xy p).1)).comp_left (g := Complex.ofReal) (by simp)

theorem divide_value (hs : 1 < s) (z b : Coeff) (hz : ‖strongMul hs z‖ < 1) (p : Plane) :
    sobolevEmbed hs (divide (strongMul hs z) b) p =
      sobolevEmbed hs b p / (1 + sobolevEmbed hs z p) := by
  have e (v : Coeff) : sobolevEmbed hs (divide (strongMul hs z) v) p *
      (1 + sobolevEmbed hs z p) = sobolevEmbed hs v p := by
    have h := congrArg (fun x => sobolevEmbed hs x p) (divide_spec hz v)
    simp only [map_add,add_apply,strongMul_apply] at h
    rw [← h]
    ring
  have hn : 1 + sobolevEmbed hs z p ≠ 0 := by
    intro he
    have h := e z
    rw [he,mul_zero] at h
    rw [← h,add_zero] at he
    exact one_ne_zero he
  exact (eq_div_iff hn).mpr (e b)

end Dust.Spectral
