import Ring.BandLift

noncomputable section
open MeasureTheory
open scoped SchwartzMap
namespace Dust.Spectral

theorem raiseBand_continuous : Continuous raiseBand :=
  continuous_id.sub ((LineDeriv.laplacianCLM ℝ Plane 𝓢(Plane, ℂ)).continuous.const_smul
    scale⁻¹)

theorem bandCoordinate_continuous {s : ℝ} {n : ℕ} (hs : s ≤ 2*n) :
    Continuous (bandCoordinate hs) :=
  (bandLift hs).continuous.comp
    ((SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane)).continuous.comp
      (raiseBand_continuous.iterate n))

end Dust.Spectral
#print axioms Dust.Spectral.bandCoordinate_continuous
