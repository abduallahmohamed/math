import Ring.SpatialClassical

noncomputable section
namespace Dust.Spectral.Spatial

def rescale (q : ℕ) (R : ℝ) (f : Space → ℝ) (x : Space) := R^q * f (R • x)

theorem rescale_partial (q : ℕ) (R : ℝ) {f : Space → ℝ}
    (hf : Differentiable ℝ f) (i : Fin 3) :
    partialD i.succ (rescale q R f) = rescale (q+1) R (partialD i.succ f) := by
  let L := R • ContinuousLinearMap.id ℝ Space
  funext x
  change fderiv ℝ (fun y => R^q * (f ∘ L) y) x (spacePart (basis i.succ)) =
    R^(q+1) * fderiv ℝ f (L x) (spacePart (basis i.succ))
  rw [fderiv_const_mul ((hf.comp L.differentiable) x),fderiv_comp x (hf _) (L.differentiable x),
    L.fderiv,smul_apply,ContinuousLinearMap.comp_apply]
  simp only [L,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,pow_succ,mul_assoc]

theorem rescale_lap (q : ℕ) (R : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ 2 f) :
    spaceLap (rescale q R f) = rescale (q+2) R (spaceLap f) := by
  have hd (i : Fin 3) : ContDiff ℝ 1 (partialD i.succ f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  funext x
  change (∑ i : Fin 3, partialD i.succ (partialD i.succ (rescale q R f)) x) =
    R^(q+2) * ∑ i : Fin 3, partialD i.succ (partialD i.succ f) (R • x)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rescale_partial q R (hf.differentiable (by norm_num)) i,
    rescale_partial (q+1) R ((hd i).differentiable one_ne_zero) i]
  rfl

theorem rescale_c2 (q : ℕ) (R : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (rescale q R f) := by
  unfold rescale
  fun_prop

end Dust.Spectral.Spatial
