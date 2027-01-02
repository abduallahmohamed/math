import Ring.SobolevCoords

noncomputable section
open FourierTransform TemperedDistribution MeasureTheory
open scoped SchwartzMap ContDiff
namespace Dust.Spectral

set_option maxHeartbeats 1200000 in
/-- For an integrable frequency representative, Sobolev membership amounts to
square integrability after multiplication by the Bessel weight. -/
theorem frequency_norm {s : ℝ} {f : Field} {a : Plane → ℂ} (ha : Integrable a)
    (hf : 𝓕 f = (ha.toL1 a : Field)) :
    MemSobolev s 2 f ↔ MemLp (fun x => ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) • a x) 2 volume := by
  let w := fun x : Plane => ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)
  have ht : (fun x => Complex.ofReal (w x)).HasTemperateGrowth := by unfold w; fun_prop
  have hc : Continuous w := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (s / 2)).1.continuous
  rw [memSobolev_iff_exists_smulLeftCLM_fourier, hf]
  have heval (g : 𝓢(Plane, ℂ)) :
        smulLeftCLM ℂ (fun x => Complex.ofReal (w x)) (ha.toL1 a : Field) g =
          ∫ x, g x • (w x • a x) := by
    rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toL1] with x hx
    rw [hx]
    simp [ht, Complex.real_smul, mul_comm, mul_assoc]
  constructor
  · rintro ⟨v, hv⟩
    have he : (fun x => w x • a x) =ᵐ[volume] v := by
      apply ae_eq_of_integral_contDiff_smul_eq
      · exact ha.locallyIntegrable.continuous_smul hc
      · exact (Lp.memLp v).locallyIntegrable (by norm_num)
      · intro g hg hgc
        have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
        have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
        have h := heval (hg₁.toSchwartzMap hg₂)
        rw [hv, Lp.toTemperedDistribution_apply] at h
        simpa [Complex.real_smul] using h.symm
    exact (Lp.memLp v).ae_eq he.symm
  · intro hm
    refine ⟨hm.toLp _, ?_⟩
    ext1 g
    rw [heval, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
end Dust.Spectral
#print axioms Dust.Spectral.frequency_norm
