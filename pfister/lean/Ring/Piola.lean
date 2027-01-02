import Ring.LocalizedLabel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace Dust.Finite

def cartDiv (v : XY → XY) (p : XY) : ℝ :=
  (fderiv ℝ v p (1,0)).1 + (fderiv ℝ v p (0,1)).2

/-- The two columns of the adjugate of the deformation derivative are
divergence-free by symmetry of mixed derivatives. No invertibility is needed. -/
theorem piola {u : XY → XY} (hu : ContDiff ℝ 2 u) (p : XY) :
    cartDiv (fun q => (1+(fderiv ℝ u q (0,1)).2, -(fderiv ℝ u q (1,0)).2)) p = 0 ∧
    cartDiv (fun q => (-(fderiv ℝ u q (0,1)).1, 1+(fderiv ℝ u q (1,0)).1)) p = 0 := by
  have hd := ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
  have hx := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((1,0) : XY) p)
  have hz := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0,1) : XY) p)
  have hs := hu.contDiffAt.isSymmSndFDerivAt (x := p) (by simp) (1,0) (0,1)
  unfold cartDiv
  erw [((hz.snd.const_add 1).prodMk hx.snd.neg).fderiv,
      (hz.fst.neg.prodMk (hx.fst.const_add 1)).fderiv]
  simp [hs]

/-- A divergence-free column differentiates a scalar without an extra term. -/
theorem cartDiv_smul {f : XY → ℝ} {v : XY → XY} {p : XY}
    (hf : DifferentiableAt ℝ f p) (hv : DifferentiableAt ℝ v p)
    (hd : cartDiv v p = 0) : cartDiv (fun x => f x • v x) p = fderiv ℝ f p (v p) := by
  have basis : (v p).1 • ((1,0) : XY) + (v p).2 • ((0,1) : XY) = v p := by
    ext <;> simp
  have h := congrArg (fderiv ℝ f p) basis
  rw [map_add,map_smul,map_smul] at h
  unfold cartDiv at *
  erw [(hf.hasFDerivAt.smul hv.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at *
  linear_combination f p * hd + h

end Dust.Finite
#print axioms Dust.Finite.piola
#print axioms Dust.Finite.cartDiv_smul
