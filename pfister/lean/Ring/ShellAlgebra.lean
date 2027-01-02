import Ring.ShellMean
import Ring.ShellPolar
import Ring.FlatSample

noncomputable section
open MeasureTheory Set Dust.Finite Dust.Spectral
namespace Dust.Clock
set_option maxHeartbeats 800000

def asC (x : XY) : ℂ := ⟨x.1,x.2⟩
def cForce (x y : XY) : ℂ := (density y : ℂ) * (asC x - asC y)⁻¹

lemma asC_norm (x : XY) : ‖asC x‖ = rad x := by
  simp [Complex.norm_def,Complex.normSq_apply,rad,asC,sq]

lemma cForce_split (x y : XY) :
    cForce x y =
      ((density y * flatPart 1 0 y (x.1-y.1) (x.2-y.2) : ℝ) : ℂ) -
      ((density y * flatPart 0 1 y (x.1-y.1) (x.2-y.2) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;>
    simp only [cForce,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.inv_re,Complex.inv_im,Complex.normSq_apply,asC,flatPart,sq] <;> ring

lemma cForce_circle (x : XY) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    cForce x (r * Real.cos θ,r * Real.sin θ) =
      (normalizedWeight r : ℂ) * (asC x - circleMap 0 r θ)⁻¹ := by
  have he : asC (r * Real.cos θ,r * Real.sin θ) = circleMap 0 r θ :=
    Complex.ext (circleMap_zero_re r θ).symm (circleMap_zero_im r θ).symm
  have hh : rad (r * Real.cos θ,r * Real.sin θ) = r := by
    simp only [rad,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hr.le]
  rw [cForce,density,he,hh]

lemma enclosed_integral (z : ℂ) :
    (∫ r in Ioi (0:ℝ), (r:ℂ) * ((normalizedWeight r : ℂ) *
      (if r < ‖z‖ then (↑(2*Real.pi) : ℂ) * z⁻¹ else 0))) =
      (mass normalizedWeight ‖z‖ : ℂ) * z⁻¹ := by
  let f := fun r : ℝ => ((normalizedWeight r * r : ℝ) : ℂ) * (↑(2*Real.pi) * z⁻¹)
  have he : (fun r : ℝ => (r:ℂ) * ((normalizedWeight r : ℂ) *
      (if r < ‖z‖ then (↑(2*Real.pi) : ℂ) * z⁻¹ else 0))) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (Iic ‖z‖).indicator f := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume ‖z‖)] with r hr
    rcases hr.lt_or_gt with h|h
    · rw [indicator_of_mem (mem_Iic.mpr h.le),ite_eq_left h]
      unfold f
      simp only [Complex.ofReal_mul]
      ring
    simp [indicator_of_notMem (show r ∉ Iic ‖z‖ from not_le.mpr h),not_lt.mpr h.le]
  rw [integral_congr_ae he,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]
  unfold f mass
  rw [integral_mul_const,integral_complex_ofReal,
    intervalIntegral.integral_of_le (norm_nonneg _),Complex.ofReal_mul]
  simp only [Complex.ofReal_mul]
  ring

lemma mass_vector (x : XY) :
    (mass normalizedWeight ‖asC x‖ : ℂ) * (asC x)⁻¹ =
    ((speedSq x * x.1 : ℝ) : ℂ) - ((speedSq x * x.2 : ℝ) : ℂ) * Complex.I := by
  rw [asC_norm]
  by_cases hr : rad x = 0
  · have he := (asC_norm x).trans hr
    have hz := norm_eq_zero.mp he
    have ha : x.1 = 0 := congrArg Complex.re hz
    have hb : x.2 = 0 := congrArg Complex.im hz
    simp [ha,hb,hz]
  have hn : (rad x)^2 = Complex.normSq (asC x) := by
    rw [← asC_norm,Complex.sq_norm]
  unfold speedSq p
  rw [ite_eq_right hr,hn]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.inv_re,Complex.inv_im,asC] <;> ring
end Dust.Clock
