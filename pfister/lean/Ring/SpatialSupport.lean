import Ring.SpatialDensity
import Ring.SpatialTube
import Ring.ClosedTube
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set
namespace Dust.Spectral

def labelRest (δ ε t : ℝ) (R J : XY → ℝ) (V : XY → XY) (H : XY → Tensor) (a : XY) :=
  restDensity δ (perturbed δ (H a)) (gammaAt δ (R a) (√(t/ε)) (V a) (H a))
    (R a) ε (J a) (density a)

theorem matter_from_labels {δ ε t : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) (hd : δ ≠ 0)
    {W : XY → XY} (hw : BaselineChart W) (hf : ∀ p, W (verticalFlip p) = verticalFlip (W p))
    {R J : XY → ℝ} {V : XY → XY} {H : XY → Tensor}
    (hm : LabelMatter δ ε t R J V H) :
    SpatialMatter ε (deform W)
      (spatialDensity ε (revolve ε (undo W)) (labelRest δ ε t R J V H)) := by
  apply spatial_matter he (spatial_chart he hw hf) hm.2.1 _ (hm.2.2.2.2.1 hd)
  intro a ha
  have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ ha
  simp [restDensity,scaledDensity,hz]

theorem matter_interior {ε : ℝ} {F : XY → XY} {ρ : Space → ℝ}
    (hm : SpatialMatter ε F ρ) {T : Tube} (ht : T.X = scaledSection ε F) :
    ∀ x, 0 < ρ x ↔ ∃ a θ, radiusSq a < 1 ∧ T.point a θ = x := by
  intro x
  rw [hm.interior]
  simp only [Tube.point,ht]
  constructor
  · rintro ⟨a,θ,ha,hx⟩
    refine ⟨![a.1,a.2],θ,?_,hx⟩
    change a.1^2+a.2^2 < 1
    simpa using (sqrt_lt (by positivity : 0 ≤ a.1^2+a.2^2) (by norm_num : (0:ℝ) ≤ 1)).mp ha
  rintro ⟨a,θ,ha,hx⟩
  refine ⟨(a 0,a 1),θ,?_,hx⟩
  change √(a 0^2+a 1^2) < 1
  apply (sqrt_lt (by positivity) (by norm_num)).mpr
  simpa [radiusSq] using ha

theorem matter_closed {ε : ℝ} {F : XY → XY} {f : Dust.Fields}
    (hm : SpatialMatter ε F f.rho) {T : Tube} (ht : T.X = scaledSection ε F) :
    ∀ x, x ∈ f.support ↔ ∃ a θ, radiusSq a ≤ 1 ∧ T.point a θ = x :=
  closedTube_of_interior (matter_interior hm ht)
end Dust.Spectral
