import Ring.FieldMirror
import Ring.PoissonAxial

noncomputable section
open MeasureTheory Dust.RelMotion
namespace Dust.Spectral.Spatial

theorem flipSpace_preserving : MeasurePreserving flipSpace := by
  let f : Fin 3 → ℝ → ℝ := ![id, Neg.neg, Neg.neg]
  have hf : ∀ i, MeasurePreserving (f i) := by
    intro i
    fin_cases i
    · exact MeasurePreserving.id volume
    · exact Measure.measurePreserving_neg volume
    · exact Measure.measurePreserving_neg volume
  have he : flipSpace = fun x i => f i (x i) := by
    funext x i
    fin_cases i <;> rfl
  rw [he]
  exact volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ) hf

theorem grav_flip_sub (x y : Space) :
    gravKernel (flipSpace x - flipSpace y) = gravKernel (x-y) := by
  unfold gravKernel radial
  congr 2
  simp [radiusSq,Dust.xy,flipSpace]
  ring

theorem mirror_poisson {B : Metric} {C : ℝ} (hc : 0 ≤ C) (hb : DecaySource C B)
    (h : FieldMirror B) : FieldMirror (poissonMetric B) := by
  intro x
  funext i j
  let f := fun y => gravKernel (flipSpace x - y) * B y i j
  have hf : Integrable f := newton_finite (K:=gravKernel) (b:=fun y => B y i j)
    (by decide : 1 ≤ 2) hc radial_cont.measurable.inv (hb i j).1.measurable
    grav_bound (hb i j).2 (flipSpace x)
  have hm := flipSpace_preserving
  have he : (∫ y, f (flipSpace y)) = ∫ y, f y := by
    rw [← integral_map hm.measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map flipSpace volume) by
        rw [hm.map_eq]; exact hf.aestronglyMeasurable), hm.map_eq]
  have hv (y : Space) : f (flipSpace y) =
      (futureSign i * futureSign j) * (gravKernel (x-y) * B y i j) := by
    unfold f
    rw [grav_flip_sub,h.apply]
    ring
  change -(∫ y, f y) / (4 * Real.pi) = futureSign i * futureSign j *
    (-(∫ y, gravKernel (x-y) * B y i j) / (4 * Real.pi))
  rw [← he]
  simp_rw [hv]
  rw [integral_const_mul]
  ring

end Dust.Spectral.Spatial
