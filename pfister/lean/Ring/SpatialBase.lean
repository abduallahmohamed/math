import Ring.Gain

noncomputable section
open MeasureTheory TemperedDistribution
open scoped SchwartzMap
namespace Dust.Spectral.Spatial
abbrev Domain := EuclideanSpace ℝ (Fin 3)
abbrev Field := 𝓢'(Domain, ℂ)
def axes := EuclideanSpace.basisFun (Fin 3) ℝ

abbrev Coeff := Lp ℂ 2 (volume : Measure Domain)


/-- The Hˢ coordinate x represents the distribution B⁻ˢ x. -/
def represent (s : ℝ) : Coeff →L[ℝ] Field :=
  ((besselPotential Domain ℂ (-s)).comp (Lp.toTemperedDistributionCLM ℂ volume 2)).restrictScalars ℝ

set_option maxHeartbeats 800000 in
theorem represented (s : ℝ) (x : Coeff) (f : Field) :
    represent s x = f ↔ besselPotential Domain ℂ s f = (x : Field) :=
  besselPotential_neg_apply_eq_iff s (x : Field) f

theorem represent_injective (s : ℝ) : Function.Injective (represent s) := by
  intro x y h
  have hx := (represented s x _).mp h
  have hy := (represented s y _).mp rfl
  exact (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ℂ) (μ := (volume : Measure Domain)) (p := 2))) (hx.symm.trans hy)

end Dust.Spectral.Spatial
