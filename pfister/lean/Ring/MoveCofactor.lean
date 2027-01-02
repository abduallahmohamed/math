import Ring.MovingNewton

noncomputable section
open scoped Matrix
namespace Dust.Spectral

/-- Multiplying the adjugate column by the differential recovers a scaled
basis vector, even when the differential is singular. -/
lemma cofactor_action (A : Space →L[ℝ] Space) (i : Fin 3) :
    A (∑ j : Fin 3, (LinearMap.toMatrix' A.toLinearMap).adjugate j i • axisStep j) =
      A.det • axisStep i := by
  let M := LinearMap.toMatrix' A.toLinearMap
  have he : axisStep i = Pi.single i 1 := by
    funext j
    simp [axisStep,spacePart,basis,Pi.single_apply]
  have hc : (∑ j : Fin 3, M.adjugate j i • axisStep j) = M.adjugate *ᵥ axisStep i := by
    rw [he,Matrix.mulVec_single_one]
    funext j
    simp [Matrix.col,axisStep,spacePart,basis,Pi.single_apply,Finset.sum_apply]
  change A.toLinearMap (∑ j : Fin 3, M.adjugate j i • axisStep j) =
    LinearMap.det A.toLinearMap • axisStep i
  rw [hc,← LinearMap.toMatrix'_mulVec,← LinearMap.det_toMatrix']
  change M *ᵥ (M.adjugate *ᵥ axisStep i) = M.det • axisStep i
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem cofactor_test {P : Space → Space} {ψ : Space → ℝ}
    (hP : ContDiff ℝ 1 P) (hd : ContDiff ℝ 1 ψ) (i : Fin 3) (x : Space) :
    (fderiv ℝ P x).det * partialD i.succ ψ (P x) =
      ∑ j : Fin 3, (LinearMap.toMatrix' (fderiv ℝ P x).toLinearMap).adjugate j i *
        partialD j.succ (ψ ∘ P) x := by
  have he := congrArg (fderiv ℝ ψ (P x)) (cofactor_action (fderiv ℝ P x) i)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  unfold partialD
  rw [fderiv_comp x (hd.differentiable one_ne_zero _) (hP.differentiable one_ne_zero _)]
  exact he.symm

end Dust.Spectral
