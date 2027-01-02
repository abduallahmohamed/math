import Ring.Field
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

open scoped ContDiff
namespace Dust.Spectral.Spatial

private theorem zoom_deriv (p : Space) (ρ : ℝ) {f : Space → ℝ} (hf : Differentiable ℝ f)
    (i : Index) (x : Space) :
    partialD i (fun z => f (p + ρ • z)) x = ρ * partialD i f (p + ρ • x) := by
  let L := ρ • ContinuousLinearMap.id ℝ Space
  have hd : HasFDerivAt (fun z : Space => p + ρ • z) L x := L.hasFDerivAt.const_add p
  have h := (hf (p + ρ • x)).hasFDerivAt.comp x hd
  change fderiv ℝ (f ∘ fun z => p + ρ • z) x (spacePart (basis i)) = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  exact map_smul (fderiv ℝ f (p + ρ • x)) ρ (spacePart (basis i))

theorem zoom_partial (p : Space) (ρ : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Index) (x : Space) :
    partialD i (fun z => f (p + ρ • z)) x = ρ * partialD i f (p + ρ • x) :=
  zoom_deriv p ρ (hf.differentiable (by norm_num)) i x

theorem zoom_second (p : Space) (ρ : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Index) (x : Space) :
    partialD i (partialD j (fun z => f (p + ρ • z))) x =
      ρ^2 * partialD i (partialD j f) (p + ρ • x) := by
  have hc : ContDiff ℝ 1 (partialD j f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hg := hc.differentiable one_ne_zero
  have hd : Differentiable ℝ (fun z => partialD j f (p + ρ • z)) :=
    hg.comp (show Differentiable ℝ (fun z : Space => p + ρ • z) by fun_prop)
  rw [funext (zoom_partial p ρ hf j),sq,mul_assoc,← zoom_deriv p ρ hg i x]
  exact DFunLike.congr_fun (fderiv_const_mul (hd x) ρ) (spacePart (basis i))

end Dust.Spectral.Spatial
