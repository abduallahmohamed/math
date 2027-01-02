import Mathlib.Analysis.Fourier.AddCircle
import Ring.ShellMean

open Real
namespace Dust.Clock

lemma wave_fourier (k : ℤ) (θ : ℝ) :
    AddCircle.fourier k (θ : AddCircle (2*π)) = circleMap 0 1 θ ^ k := by
  rw [AddCircle.fourier_coe_apply]
  simp only [circleMap,zero_add,Complex.ofReal_one,one_mul,← Complex.exp_intCast_mul]
  congr 1
  have hn : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem wave_unique {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f (2*π))
    (hz : ∀ k : ℤ, (∫ θ in (0:ℝ)..2*π, circleMap 0 1 θ ^ (-k) * f θ) = 0) :
    ∀ θ, f θ = 0 := by
  let : Fact (0 < 2*π) := ⟨by positivity⟩
  have hg : Continuous hp.lift := by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact hc
  let g : C(AddCircle (2*π),ℂ) := ⟨hp.lift,hg⟩
  have he (θ : ℝ) : g θ = f θ := hp.lift_coe θ
  have h0 : AddCircle.fourierCoeff g = 0 := by
    funext k
    rw [AddCircle.fourierCoeff_eq_intervalIntegral g k 0,zero_add]
    simp only [wave_fourier,smul_eq_mul,he,hz,smul_zero,Pi.zero_apply]
  have hs : Summable (AddCircle.fourierCoeff g) := h0.symm ▸ summable_zero
  intro θ
  rw [← he θ]
  have hh := AddCircle.hasSum_fourier_series_apply_of_summable hs (θ : AddCircle (2*π))
  simp only [h0,Pi.zero_apply,zero_smul] at hh
  exact hh.unique hasSum_zero

end Dust.Clock
