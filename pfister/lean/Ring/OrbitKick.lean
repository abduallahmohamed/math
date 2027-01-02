import Ring.OrbitField
import Ring.ParamExtension
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {u : XY → XY} {F : ℝ → OrbitState → OrbitState}

def kickForce (δ ε t : ℝ) (W : XY → XY) (U : Metric) (v p : XY) : XY :=
  let x := atMeridian ε W p
  let V := sectionVelocity W p + v
  let b := RelMotion.rateAt δ (radiusAt ε W p) (√(t/ε)) V (U x)
  RelMotion.force U (trialMetric δ U x)⁻¹ x ε δ (radiusAt ε W p) b V

def orbitInput (r : ℝ) (W : XY → XY) (p : XY) : OrbitState :=
  (deform W p,(√(speedSq (r,0)))⁻¹ • sectionVelocity W p)

end Dust.Spectral
