import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set MeasureTheory
namespace Dust.Finite

abbrev XY := ℝ × ℝ

def labelMass (s : Set XY) (w : XY → ℝ) : Measure s :=
  (volume.comap (Subtype.val : s → XY)).withDensity fun y : s => ENNReal.ofReal (w y)

def mappedWeight (s : Set XY) (X : XY → XY) (A : XY → XY →L[ℝ] XY) (w : XY → ℝ)
    (p : XY) : ℝ :=
  let y := Function.invFunOn X s p
  w y / (A y).det

theorem density_transport {s : Set XY} {X : XY → XY} {A : XY → XY →L[ℝ] XY}
    {w : XY → ℝ} (hs : MeasurableSet s) (hw : Measurable w)
    (hp : ∀ y ∈ s, 0 ≤ w y) (ha : ∀ y ∈ s, HasFDerivWithinAt X (A y) s y)
    (hi : InjOn X s) (hj : ∀ y ∈ s, 0 < (A y).det) (f : XY → ℝ) :
    (∫ y : s, f (X y) ∂labelMass s w) =
      ∫ p in X '' s, mappedWeight s X A w p * f p := by
  unfold labelMass
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    integral_image_eq_integral_abs_det_fderiv_smul volume hs ha hi]
  rw [← integral_subtype_comap hs]
  apply integral_congr_ae
  filter_upwards with y
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp y y.property), mappedWeight,
    hi.leftInvOn_invFunOn y.property, abs_of_pos (hj y y.property)]
  have h := (hj y y.property).ne'
  field_simp

theorem label_integral {s : Set XY} {w : XY → ℝ} (hs : MeasurableSet s) (hw : Measurable w)
    (hp : ∀ y ∈ s, 0 ≤ w y) (g : XY → ℝ) :
    (∫ y : s, g y ∂labelMass s w) = ∫ y in s, w y * g y := by
  unfold labelMass
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), ← integral_subtype_comap hs]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (hp y y.property), smul_eq_mul]

lemma label_finite {s : Set XY} {w : XY → ℝ} (hs : MeasurableSet s)
    (hi : IntegrableOn w s) : IsFiniteMeasure (labelMass s w) := by
  exact isFiniteMeasure_withDensity_ofReal
    ((integrableOn_iff_comap_subtypeVal hs).mp hi).hasFiniteIntegral

end Dust.Finite
#print axioms Dust.Finite.density_transport
