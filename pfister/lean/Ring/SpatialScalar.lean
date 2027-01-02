import Ring.ForceHs

noncomputable section
namespace Dust.Spectral.Spatial
variable {s : ℝ}

def scalar (h : 3/2 < s) (a : Coeff) (x : Space) :=
  (sobolevEmbed h a (WithLp.toLp 2 x)).re

theorem scalar_continuous (h : 3/2 < s) (a : Coeff) : Continuous (scalar h a) :=
  Complex.continuous_re.comp ((sobolevEmbed h a).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous)

private theorem scalar_line (hs : 3/2 < s-1) (a : Coeff) (x : Space) (k : Fin 3) :
    HasLineDerivAt ℝ (scalar (show 3/2 < s by linarith) a)
      (scalar hs (diff s k a) x) x (axisStep k) := by
  have he : WithLp.toLp 2 (axisStep k) = axes k := by
    ext j
    simp [axisStep,spacePart,basis,axes,EuclideanSpace.basisFun_apply,Pi.single_apply]
  unfold HasLineDerivAt scalar
  simp only [WithLp.toLp_add, WithLp.toLp_smul, he]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
    (embed_derivative hs a k (WithLp.toLp 2 x))

theorem scalar_c1 (hs : 3/2 < s-1) (a : Coeff) :
    ContDiff ℝ 1 (scalar (show 3/2 < s by linarith) a) := by
  let g := fun k => scalar hs (diff s k a)
  have hg (k : Fin 3) : Continuous (g k) := scalar_continuous hs _
  have hd := axis_differentiable hg (scalar_line hs a)
  refine contDiff_one_iff_fderiv.mpr ⟨hd,?_⟩
  have ht : Continuous (fun x => ∑ i : Fin 3, g i x •
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)) := by fun_prop
  apply ht.congr
  intro x
  have eq (k : Fin 3) : fderiv ℝ (scalar (show 3/2 < s by linarith) a) x (axisStep k) = g k x :=
    ((hd x).hasFDerivAt.hasLineDerivAt (axisStep k)).unique (scalar_line hs a x k)
  ext v
  have he : v = ∑ k : Fin 3, v k • axisStep k := by
    ext i
    simp [axisStep,spacePart,basis,Pi.single_apply,Finset.sum_apply]
  conv_rhs => rw [he,map_sum]
  simp [eq,mul_comm]

theorem scalar_partial (hs : 3/2 < s-1) (a : Coeff) (k : Fin 3) (x : Space) :
    partialD k.succ (scalar (show 3/2 < s by linarith) a) x = scalar hs (diff s k a) x :=
  (((scalar_c1 hs a).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt
    (axisStep k)).unique (scalar_line hs a x k)

end Dust.Spectral.Spatial
