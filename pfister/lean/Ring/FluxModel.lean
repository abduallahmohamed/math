import Ring.GaugeFlux
noncomputable section
namespace Dust.Spectral
abbrev fluxData := gaugeVec × (Fin 3 → gaugeVec)
abbrev fluxCoeff := Tensor × (Index → Tensor)

def jetD (P : fluxData) (a b : Index) : ℝ := Fin.cases 0 (fun i => P.2 i b) a
def jetCov (K : fluxCoeff) (P : fluxData) (a b : Index) : ℝ :=
  jetD P a b - ∑ k, K.2 k a b * P.1 k
def jetSym (K : fluxCoeff) (P : fluxData) : Tensor :=
  Matrix.of fun a b => (jetCov K P a b + jetCov K P b a) / 2
def jetLift (K : fluxCoeff) (P : fluxData) (a b : Index) : ℝ :=
  (∑ i, ∑ j, K.1 a i * jetSym K P i j * K.1 b j) -
    (matContract K.1 (jetSym K P) / 2) * K.1 a b
def jetFlux (K : fluxCoeff) (P : fluxData) (i : Fin 3) : gaugeVec :=
  WithLp.toLp 2 fun b => (2 * Dust.flat b b) * jetLift K P i.succ b -
    (jetD P b i.succ - if i.succ = b then ∑ j : Fin 3, jetD P j.succ j.succ else 0)
def jetSource (K : fluxCoeff) (P : fluxData) : gaugeVec :=
  WithLp.toLp 2 fun b => -(2 * Dust.flat b b) * (∑ a, ∑ c,
    (K.2 a a c * jetLift K P c b + K.2 b a c * jetLift K P a c))
def jetError (K : fluxCoeff) (P : fluxData) : ℝ :=
  (∑ i, ‖P.2 i - jetFlux K P i‖^2) + ‖jetSource K P‖^2
def jetEnergy (P : fluxData) : ℝ := (∑ i, ‖P.2 i‖^2) + ‖P.1‖^2
def flatCoeff : fluxCoeff := (Dust.flat,0)

def gaugeCoeff (F : Dust.Fields) (x : Space) (r : ℝ) : fluxCoeff :=
  (F.gi x, fun k => Matrix.of fun a b => r * F.Γ k a b x)
def gaugeData (F : Dust.Fields) (x : Dust.Gauge.Space) (r : ℝ) : fluxData :=
  (r⁻¹ • asEuclid F.gaugeCovector x,
    fun i => asEuclid (spaceGrad F.gaugeCovector i) x)
end Dust.Spectral
