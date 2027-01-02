import Ring.SpatialLaw
import Ring.GlobalGradient

noncomputable section
open MeasureTheory
namespace Dust.Spectral.Spatial

/-- Pass a Cartesian real field to the complex Hilbert space for spatial Fourier analysis. -/
def toCoeff : Lp ℝ 2 (volume : Measure Space) →L[ℝ] Coeff :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure Domain)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (fun p : Domain => p.ofLp)
      (PiLp.volume_preserving_ofLp (Fin 3))).toContinuousLinearMap

theorem toCoeff_ae (x : Lp ℝ 2 (volume : Measure Space)) :
    toCoeff x =ᵐ[volume] fun p : Domain => (x p.ofLp : ℂ) := by
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  apply (Complex.ofRealCLM.coeFn_compLpL (Lp.compMeasurePreserving _ hm x)).trans
  filter_upwards [Lp.coeFn_compMeasurePreserving x hm] with p hp
  exact congrArg Complex.ofRealCLM hp

end Dust.Spectral.Spatial
