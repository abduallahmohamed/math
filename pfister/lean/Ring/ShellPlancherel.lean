import Ring.SpatialAlgebra

noncomputable section
open FourierTransform TemperedDistribution MeasureTheory
namespace Dust.Spectral.Spatial

set_option maxHeartbeats 800000 in
theorem shell_plancherel {s : ℝ} {x : Coeff} {a : Domain → ℂ} (ha : Integrable a)
    (h : 𝓕 (represent s x) = freqField ha)
    (hw : MemLp (fun p => weight s p • a p) 2 volume) :
    ‖hw.toLp _‖ = ‖x‖ := by
  have ht : (fun p => Complex.ofReal (weight s p)).HasTemperateGrowth := by
    unfold weight
    fun_prop
  have hf : 𝓕 (besselPotential Domain ℂ s (represent s x)) = 𝓕 (x : Field) :=
    congrArg (fun f : Field => 𝓕 f) ((represented s x _).mp rfl)
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply, h,
    Lp.fourier_toTemperedDistribution_eq] at hf
  have he : (𝓕 x : Coeff) = hw.toLp _ := by
    apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure Domain)) (p := 2))
    refine hf.symm.trans ?_
    change smulLeftCLM ℂ (fun p => Complex.ofReal (weight s p)) (ha.toL1 a : Field) =
      (hw.toLp _ : Field)
    ext1 g
    rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toL1, hw.coeFn_toLp] with p hp hwp
    rw [hp,hwp]
    simp [ht, Complex.real_smul, mul_comm, mul_assoc]
  rw [← he, Lp.norm_fourier_eq]

end Dust.Spectral.Spatial
