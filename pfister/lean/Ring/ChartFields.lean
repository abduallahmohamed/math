import Ring.LapDerivative
import Ring.SliceMass
import Ring.SliceStar
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set MeasureTheory
namespace Dust.Spectral

def radiusAt (ε : ℝ) (W : XY → XY) (a : XY) := 1 + ε * (deform W a).1
def areaAt (W : XY → XY) (a : XY) := (fderiv ℝ (deform W) a).det

structure ChartFields (δ ε t : ℝ) (W V : XY → XY) (H : XY → Tensor)
    (f : Dust.Fields) : Prop where
  matter : chartMatter δ ε t W V H
  density : f.rho = spatialDensity ε (revolve ε (undo W))
    (labelRest δ ε t (radiusAt ε W) (areaAt W) V H)
  metric : ∀ a, rad a ≤ 1 → f.g (atMeridian ε W a) = perturbed δ (H a)
  velocity : ∀ a, rad a ≤ 1 → f.u (atMeridian ε W a) =
    fourVelocity δ (radiusAt ε W a) (√(t/ε)) (V a) (H a)

variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields} {T : Tube}

lemma at_meridian_point (hx : T.X = scaledSection ε (deform W)) (a : Disk) :
    T.point a 0 = atMeridian ε W (a 0,a 1) := by
  ext i
  fin_cases i <;> simp [Tube.point,hx,scaledSection,atMeridian,cylinder]

lemma rad_disk {a : Disk} (ha : radiusSq a ≤ 1) : rad (a 0,a 1) ≤ 1 := by
  exact sqrt_le_iff.mpr ⟨zero_le_one,by simpa [radiusSq] using ha⟩

theorem ChartFields.circulation (h : ChartFields δ ε t W (sectionVelocity W) H f)
    (he : 0 < ε) (hw : BaselineChart W)
    (hx : T.X = scaledSection ε (deform W)) (hr : T.rate = lapRate δ ε) :
    ∀ a, radiusSq a ≤ 1 → projected f T a 0 =
      f.u (T.point a 0) 0 • fderiv ℝ T.X a (T.turn a) := by
  intro a ha
  unfold projected
  rw [lap_derivative he hw hx hr,at_meridian_point hx,h.velocity _ (rad_disk ha)]
  ext i
  fin_cases i <;> simp [fourVelocity,RelMotion.velocity]

theorem ChartFields.momentum (h : ChartFields δ ε t W V H f)
    (hd : 0 < δ) (hx : T.X = scaledSection ε (deform W)) :
    0 < δ * √(t/ε) ∧ ∀ a, radiusSq a ≤ 1 →
      pairing (f.g (T.point a 0)) (f.u (T.point a 0)) (axial (T.point a 0)) = δ * √(t/ε) := by
  refine ⟨mul_pos hd h.matter.1.1,?_⟩
  intro a ha
  rw [at_meridian_point hx,h.metric _ (rad_disk ha),h.velocity _ (rad_disk ha)]
  have ha' : (a 0,a 1) ∈ closedRegion 2 := by
    change a 0 ^ 2 + a 1 ^ 2 ≤ 2 ^ 2
    unfold radiusSq at ha
    linarith
  exact (h.matter.1.2.2.2.2.2 _ ha').2.2.1 _
end Dust.Spectral
