import Ring.NewtonExpansion
import Ring.Inversion
import Ring.JetCompact
noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction
namespace Dust.Spectral

abbrev puncturedSpace := {z : Space // z ≠ 0}
abbrev movingPair := Space × puncturedSpace
abbrev pairAmp := movingPair →ᵇ ℝ
abbrev spatialAmp := Space →ᵇ ℝ

def pairValue (A : pairAmp) (x z : Space) : ℝ :=
  if h : z = 0 then 0 else A (x,⟨z,h⟩)

def pairDensity (n : ℕ) (A : pairAmp) (x z : Space) : ℝ :=
  (radial z)⁻¹ ^ n * massWeight (x-z) * pairValue A x z

def pairIntegral (n : ℕ) (A : pairAmp) (x : Space) : ℝ :=
  (1 + radial x)^n * ∫ z, pairDensity n A x z

end Dust.Spectral
