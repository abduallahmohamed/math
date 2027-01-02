import Ring.Density
import Ring.Finite

noncomputable section
open MeasureTheory Metric Set Dust.Force
namespace Dust.Finite

/-- Cartesian coordinates of an element of the Euclidean label plane. -/
def xy : Plane ≃L[ℝ] XY :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

lemma xy_apply (p : Plane) : xy p = (p 0, p 1) := rfl

lemma xy_volume : MeasurePreserving xy volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma xy_integral (R : ℝ) (g : XY → ℝ) :
    (∫ q in xy '' ball 0 R, g q) = ∫ q in ball 0 R, g (xy q) :=
  xy_volume.setIntegral_image_emb xy.toHomeomorph.measurableEmbedding g _

lemma xy_norm_sq (p : Plane) : (xy p).1^2 + (xy p).2^2 = ‖p‖^2 := by
  simp [xy_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma xy_ball (R : ℝ) (hr : 0 < R) :
    xy '' ball 0 R = {p : XY | p.1^2 + p.2^2 < R^2} := by
  ext p
  obtain ⟨q, rfl⟩ := xy.surjective p
  rw [xy.injective.mem_set_image, mem_ball, dist_zero_right, mem_ofPred_eq, xy_norm_sq]
  exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm

end Dust.Finite
#print axioms Dust.Finite.xy_integral
#print axioms Dust.Finite.xy_ball
