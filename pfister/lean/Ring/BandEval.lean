import Ring.BandLift

noncomputable section
namespace Dust.Spectral
variable {t : ℝ}

def bandEval (ht : 1 < t) (p : Plane) : Coeff →L[ℝ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℝ p).comp (sobolevEmbed ht)

theorem bandEval_apply (ht : 1 < t) (p : Plane) (x : Coeff) :
    bandEval ht p x = sobolevEmbed ht x p := rfl

theorem bandEval_sep (ht : 1 < t) (x : Coeff) (h : ∀ p, bandEval ht p x = 0) :
    x = 0 := by
  apply sobolevEmbed_injective ht
  rw [map_zero]
  ext1 p
  exact h p

end Dust.Spectral
#print axioms Dust.Spectral.bandEval_sep
