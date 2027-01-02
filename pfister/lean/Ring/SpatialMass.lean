import Ring.ChartFields
import Ring.SpinDet
import Ring.CylIntegral

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set MeasureTheory
namespace Dust.Spectral

def restIntegrand (f : Dust.Fields) (x : Space) :=
  f.rho x * (√(-(f.g x).det) * f.u x 0)

variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

lemma ChartFields.spatial (h : ChartFields δ ε t W V H f) :
    SpatialMatter ε (deform W) f.rho := by rw [h.density]; exact h.matter.2.1

theorem ChartFields.spatial_mass (h : ChartFields δ ε t W V H f)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hg : ∀ θ x v w, pairing (f.g (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
      pairing (f.g x) v w)
    (hu : ∀ θ, ∀ x ∈ f.support, f.u (spin θ x) = liftSpin θ (f.u x)) :
    (∫ x, restIntegrand f x) = π * δ^2 := by
  have hs (θ : ℝ) (x : Space) : restIntegrand f (spin θ x) = restIntegrand f x := by
    unfold restIntegrand
    rw [h.spatial.axial,spin_det hg]
    rcases (h.spatial.sign x).eq_or_lt with hz|hp
    · rw [← hz,zero_mul,zero_mul]
    rw [hu θ x (subset_closure (show x ∈ {x | 0 < f.rho x} from hp))]
    rfl
  let ρ := labelRest δ ε t (radiusAt ε W) (areaAt W) V H
  let K := fun a => √(-(perturbed δ (H a)).det) *
    gammaAt δ (radiusAt ε W a) (√(t/ε)) (V a) (H a)
  let k := fun x => √(-(f.g x).det) * f.u x 0
  have hv (a : XY) (ha : 1 ≤ rad a) : ρ a = 0 := by
    have hz : Dust.Clock.density a = 0 := normalizedWeight_spec.1.vacuum _ ha
    simp [ρ,labelRest,restDensity,scaledDensity,hz]
  have hk (a : XY) (ha : rad a < 1) : k (atMeridian ε W a) = K a := by
    unfold k K
    rw [h.metric a ha.le,h.velocity a ha.le]
    simp [fourVelocity,RelMotion.velocity]
  rw [cyl_integral_all hs]
  simp only [restIntegrand,h.density]
  rw [slice_mass he hw hv hk]
  exact h.matter.1.2.2.2.1

theorem spatial_integrable {δ : ℝ} (hd : 0 < δ)
    (hm : (∫ x, restIntegrand f x) = π * δ^2) : Integrable (restIntegrand f) := by
  by_contra hi
  rw [integral_undef hi] at hm
  exact (mul_pos pi_pos (sq_pos_of_pos hd)).ne hm
end Dust.Spectral
