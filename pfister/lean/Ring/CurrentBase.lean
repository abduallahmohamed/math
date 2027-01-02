import Ring.CurrentRate
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

structure AxialFields (f : Dust.Fields) : Prop where
  metric : ∀ θ x v w, pairing (f.g (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
    pairing (f.g x) v w
  flow : ∀ θ, ∀ x ∈ f.support, f.u (spin θ x) = liftSpin θ (f.u x)

lemma ChartFields.integrand (h : ChartFields δ ε t W V H f)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hc : CurrentRegular f) {a : XY} (ha : rad a ≤ 1) :
    restIntegrand f (atMeridian ε W a) * (radiusAt ε W a * ε^2 * areaAt W a) =
      δ^2/2 * Dust.Clock.density a := by
  have hp : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
  have hm : MassRegular (f.g (atMeridian ε W a)) (f.u (atMeridian ε W a) 0)
      (radiusAt ε W a) ε (areaAt W a) :=
    ⟨hc.negative _,h.future_base ha,hp,he.1,hw.small.positive _⟩
  have hg : f.u (atMeridian ε W a) 0 =
      gammaAt δ (radiusAt ε W a) (√(t/ε)) (V a) (H a) := by
    rw [h.velocity a ha]
    simp [fourVelocity,RelMotion.velocity]
  have hz := hm.scaled_mass (Dust.Clock.density a)
  unfold restIntegrand
  rw [h.density,spatialDensity,meridian_label hw he hp,h.metric a ha,hg]
  rw [h.metric a ha,hg] at hz
  unfold labelRest restDensity
  unfold massFactor at hz
  rw [show δ^2/2 * Dust.Clock.density a = δ^2 * (Dust.Clock.density a / 2) by ring,← hz]
  ring

lemma ChartFields.base_occupied (h : ChartFields δ ε t W V H f) {a : XY} (ha : rad a < 1) :
    0 < f.rho (atMeridian ε W a) := by
  apply (h.spatial.interior _).mpr
  refine ⟨a,0,ha,?_⟩
  ext i
  fin_cases i <;> simp [cylinder,atMeridian]

def localFlow (δ R b : ℝ) (v : XY) : Space := ![δ * v.1,δ * R * b,δ * v.2]

lemma ChartFields.current_spin (h : ChartFields δ ε t W V H f)
    (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hs : AxialFields f) {p : Space} (ha : rad (p 0,p 1) < 1) :
    let a := (p 0,p 1)
    massCurrent f (tubeMap ε W p) = restIntegrand f (atMeridian ε W a) •
      spin (p 2) (localFlow δ (radiusAt ε W a) (fieldRate δ ε W f a) (V a)) := by
  intro a
  have hb : atMeridian ε W a ∈ f.support :=
    subset_closure (show atMeridian ε W a ∈ {x | 0 < f.rho x} from h.base_occupied ha)
  rw [base_spin,h.rate_eq hd he hw ha.le]
  ext i
  unfold massCurrent restIntegrand
  rw [spin_det hs.metric,h.spatial.axial,hs.flow _ _ hb,h.velocity _ ha.le]
  fin_cases i <;> simp [fourVelocity,RelMotion.velocity,localFlow,liftSpin,spin,
    rotation,xy,spacePart,a] <;> ring
end Dust.Spectral
