import Ring.SpaceTest

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lifted gradient agrees almost everywhere with the physical derivative
evaluated in the moving chart. -/
theorem moving_toCoeff (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ (b : spatialAmp) (k : Fin 3),
      toCoeff (globalGradient L k (v,b)) =ᵐ[volume] fun p : Domain =>
        (partialD k.succ (physicalNewton (movingDensity L v b))
          (movedPoint L v p.ofLp) : ℂ) := by
  filter_upwards [globalGradient_physical L] with v hv
  intro b k
  apply (toCoeff_ae _).trans
  have hm := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving
  filter_upwards [hm.ae (hv b k)] with p hp
  exact congrArg Complex.ofReal hp

def forceCoords (L : SpaceChange E) (p : E × spatialAmp) : Vec :=
  fun k => toCoeff (globalGradient L k p)

theorem forceCoords_smooth (L : SpaceChange E) (b : spatialAmp) :
    ContDiffAt ℝ ∞ (forceCoords L) (0,b) := by
  apply contDiffAt_pi.mpr
  intro k
  exact toCoeff.contDiff.contDiffAt.comp (0,b) (globalGradient_smooth L k b)

end Dust.Spectral.Spatial
