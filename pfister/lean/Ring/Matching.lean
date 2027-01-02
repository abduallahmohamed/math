import Ring.Coordinates
import Ring.PhysicalField
import Ring.FieldLimit

noncomputable section
open MeasureTheory Metric Set Dust.Force
namespace Dust.Finite

/-- Evaluate the physical field at the position of a label. -/
def fieldAtLabel (R : ℝ) (X : Plane → Plane) (w : Plane → ℝ) (U : XY → Scalar) (p : Plane) :=
  physical (labelMass (xy '' ball 0 R) (w ∘ xy.symm))
    (fun q : xy '' ball 0 R => (xy ∘ X ∘ xy.symm) q) U (xy (X p))

variable {R : ℝ} {w : Plane → ℝ} (hw : Measurable w) (hp : ∀ q ∈ ball 0 R, 0 ≤ w q)
include hw hp

theorem fieldAtLabel_eq (X : Plane → Plane) (U : XY → Scalar) (p : Plane) :
    fieldAtLabel R X w U p =
      ∫ q in ball 0 R, w q * U (xy (X q)) ((X p-X q) 0) ((X p-X q) 1) := by
  have hs : MeasurableSet (xy '' ball 0 R) := xy.toHomeomorph.measurableEmbedding.measurableSet_image' measurableSet_ball
    (s := ball (0 : Plane) R)
  have hn : ∀ i ∈ xy '' ball 0 R, 0 ≤ (w ∘ xy.symm) i := by
    rintro _ ⟨q,hq,rfl⟩
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hp q hq
  unfold fieldAtLabel
  rw [physical_integral hs (hw.comp xy.symm.continuous.measurable) hn
    (xy ∘ X ∘ xy.symm), xy_integral]
  simp only [sample, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem physical_kernel (X : Plane → Plane) (ε a b : ℝ) (p : Plane) :
    fieldAtLabel R X w (radialPart ε a b) p =
      ∫ q in ball 0 R, kernel ε a b X w p q :=
  fieldAtLabel_eq hw hp X (radialPart ε a b) p

theorem physical_log (X : Plane → Plane) (a b : ℝ) (p : Plane) :
    fieldAtLabel R X w (fun _ x z => a * flatX x z + b * flatZ x z) p =
      ∫ q in ball 0 R, project a b (logKernel w X p q) := by
  rw [fieldAtLabel_eq hw hp]
  apply setIntegral_congr_fun measurableSet_ball
  intro q _
  simp only [project_log]
  simp only [flatX, flatZ, ← mul_div_assoc, ← add_div]

theorem physical_flatX (X : Plane → Plane) (p : Plane) :
    fieldAtLabel R X w (fun _ => flatX) p =
      ∫ q in ball 0 R, project 1 0 (logKernel w X p q) := by
  simpa only [one_mul, zero_mul, add_zero] using physical_log hw hp X 1 0 p

theorem physical_flatZ (X : Plane → Plane) (p : Plane) :
    fieldAtLabel R X w (fun _ => flatZ) p =
      ∫ q in ball 0 R, project 0 1 (logKernel w X p q) := by
  simpa only [one_mul, zero_mul, zero_add] using physical_log hw hp X 0 1 p

end Dust.Finite
#print axioms Dust.Finite.physical_kernel
#print axioms Dust.Finite.physical_log
