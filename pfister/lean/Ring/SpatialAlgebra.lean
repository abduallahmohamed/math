import Ring.SpatialYoung
import Ring.SpatialProduct
import Ring.SpatialEmbed
import Ring.BilinearLift

noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped BoundedContinuousFunction
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
variable {s : ℝ} (hs : 3/2 < s)
include hs

theorem embed_of_frequency (x : Coeff) {a : Domain → ℂ} (ha : Integrable a)
    (h : 𝓕 (represent s x) = freqField ha) :
    (sobolevEmbed hs x : Domain → ℂ) = 𝓕⁻ a := by
  have e : (fourierLift_exists hs).choose x = ha.toL1 a :=
    (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure Domain)) (p := 1)))
      (((fourierLift_exists hs).choose_spec x).trans h)
  change (Real.Lp.fourierTransformInvCLM Domain ℂ ((fourierLift_exists hs).choose x) : Domain → ℂ) = _
  rw [e,Real.Lp.fourierTransformInvCLM_apply]
  exact Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr ha)

theorem embed_witness (x : Coeff) :
    ∃ a : Domain → ℂ, ∃ ha : Integrable a, 𝓕 (represent s x) = freqField ha ∧
      MemLp (fun p => weight s p • a p) 2 volume := by
  let a := (fourierLift_exists hs).choose x
  have ha := memLp_one_iff_integrable.mp (Lp.memLp a)
  have h : 𝓕 (represent s x) = freqField ha := by
    rw [freqField, Integrable.toL1_coeFn]
    exact ((fourierLift_exists hs).choose_spec x).symm
  exact ⟨a,ha,h,(frequency_norm (s := s) ha h).mp ⟨x,(represented s x _).mp rfl⟩⟩

theorem embed_product (x y : Coeff) :
    ∃ z, sobolevEmbed hs z = sobolevEmbed hs x * sobolevEmbed hs y := by
  obtain ⟨a,ha,hx,hA⟩ := embed_witness hs x
  obtain ⟨b,hb,hy,hB⟩ := embed_witness hs y
  have hc := integrable_freqConv ha hb
  have he : 𝓕 (𝓕⁻ (freqField hc)) = freqField hc := fourier_fourierInv_eq _
  obtain ⟨z,hz⟩ := (frequency_norm (s := s) hc he).mpr
    (weighted_young (by linarith) ha hb hA hB)
  have h : 𝓕 (represent s z) = freqField hc := by rw [(represented s z _).mpr hz,he]
  refine ⟨z,BoundedContinuousFunction.ext fun p => ?_⟩
  change (sobolevEmbed hs z : Domain → ℂ) p =
    (sobolevEmbed hs x : Domain → ℂ) p * (sobolevEmbed hs y : Domain → ℂ) p
  rw [embed_of_frequency hs z hc h,embed_of_frequency hs x ha hx,embed_of_frequency hs y hb hy]
  exact inv_freqConv ha hb p

theorem algebra_exists :
    ∃ S : Coeff →L[ℝ] Coeff →L[ℝ] Coeff, ∀ x y,
      sobolevEmbed hs (S x y) = sobolevEmbed hs x * sobolevEmbed hs y :=
  bilinear_lift (sobolevEmbed hs) (sobolevEmbed_injective hs)
    (fun x => (ContinuousLinearMap.mul ℝ (Domain →ᵇ ℂ) (sobolevEmbed hs x)).comp (sobolevEmbed hs))
    (fun x y => mul_comm (sobolevEmbed hs x) (sobolevEmbed hs y)) (embed_product hs)

def strongMul (hs : 3/2 < s) := (algebra_exists hs).choose

theorem strongMul_apply (x y : Coeff) (p : Domain) :
    sobolevEmbed hs (strongMul hs x y) p = sobolevEmbed hs x p * sobolevEmbed hs y p := by
  rw [strongMul,(algebra_exists hs).choose_spec]
  rfl

theorem strongMul_bound (x : Coeff) :
    ‖strongMul hs x‖ ≤ ‖strongMul hs‖ * ‖x‖ := (strongMul hs).le_opNorm x

end Dust.Spectral.Spatial
