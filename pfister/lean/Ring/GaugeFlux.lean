import Ring.ContractedBianchi
import Ring.Gauge
noncomputable section
open scoped ContDiff
namespace Dust.Spectral

def nullFlux (C : Index → Space → ℝ) (i : Fin 3) (b : Index) (x : Space) :=
  partialD b (C i.succ) x - if i.succ = b then ∑ j : Fin 3, partialD j.succ (C j.succ) x else 0

def correctedFlux (F : Dust.Fields) (i : Fin 3) (b : Index) (x : Space) :=
  (2 * Dust.flat b b) * F.traceLift F.gaugeCorrection i.succ b x -
    nullFlux F.gaugeCovector i b x

def connectionSource (F : Dust.Fields) (b : Index) (x : Space) :=
  -(2 * Dust.flat b b) * (∑ a, ∑ c,
    (F.Γ a a c x * F.traceLift F.gaugeCorrection c b x +
      F.Γ b a c x * F.traceLift F.gaugeCorrection a c x))

abbrev gaugeVec := EuclideanSpace ℝ Index
def asEuclid (C : Index → Space → ℝ) (x : Dust.Gauge.Space) : gaugeVec :=
  WithLp.toLp 2 (fun b => C b (WithLp.ofLp x))
def spaceGrad (C : Index → Space → ℝ) (i : Fin 3) (b : Index) :=
  partialD i.succ (C b)
end Dust.Spectral
