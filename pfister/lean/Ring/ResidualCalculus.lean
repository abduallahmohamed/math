import Ring.SymmetricOperator
noncomputable section
namespace Dust.Spectral
variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem residual_calculus (A T : E →L[ℝ] Y) (L : E →L[ℝ] X) (C : E →L[ℝ] ℝ)
    (f : X → Y) (u : X) (hf : ContDiffAt ℝ 1 f u) :
    HasFDerivAt (fun z => (A z + (f (u + L z) - f u) - T z,C z))
      ((A + (fderiv ℝ f u).comp L - T).prod C) 0 := by
  have hd : HasFDerivAt f (fderiv ℝ f u) (u + L 0) := by
    rw [map_zero,add_zero]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hg := (hd.comp 0 (L.hasFDerivAt.const_add u)).sub_const (f u)
  exact ((A.hasFDerivAt.add hg).sub T.hasFDerivAt).prodMk C.hasFDerivAt

lemma residual_origin (A T : E →L[ℝ] Y) (L : E →L[ℝ] X) (C : E →L[ℝ] ℝ)
    (f : X → Y) (u : X) :
    (A 0 + (f (u + L 0) - f u) - T 0,C 0) = (0 : Y × ℝ) := by simp

end Dust.Spectral
