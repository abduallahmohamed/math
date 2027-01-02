import Ring.ExtendedBranch

open Filter Topology
namespace Dust.Spectral

variable {P E F U V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Second derivatives of a translated force, with the principal term removed.
The two directions may coincide, as in each summand of the label Laplacian. -/
theorem shift_remainder {Z : P → E} {G : E → F} {x : P}
    (hz : ContDiffAt ℝ 2 Z x) (hg : ContDiffAt ℝ 2 G (Z x)) (a b : P) :
    fderiv ℝ (fderiv ℝ (G ∘ Z)) x a b -
      fderiv ℝ G (Z x) (fderiv ℝ (fderiv ℝ Z) x a b) =
      fderiv ℝ (fderiv ℝ G) (Z x) (fderiv ℝ Z x a) (fderiv ℝ Z x b) := by
  have h : fderiv ℝ (G ∘ Z) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ G (Z y)).comp (fderiv ℝ Z y)) := by
    filter_upwards [hz.eventually (by simp),hz.continuousAt.eventually (hg.eventually (by simp))]
      with y hy hf
    exact fderiv_comp y (hf.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have dZ := (hz.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have dG := (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (dG.hasFDerivAt.comp x (hz.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    dZ.hasFDerivAt
  rw [h.fderiv_eq]
  erw [hd.fderiv]
  exact add_sub_cancel_left _ _

private theorem clm_second_zero (i : U →L[ℝ] E) (x a b : U) :
    fderiv ℝ (fderiv ℝ i) x a b = 0 := by
  have h : fderiv ℝ i = Function.const U i := funext fun _ => i.fderiv
  rw [h,fderiv_const]
  rfl

/-- Compatibility on a neighborhood in the stronger space suffices for
compatibility of the Hessians under the two inclusions. -/
theorem shift_hessian_compatible (i : U →L[ℝ] E) (j : V →L[ℝ] F)
    {G : E → F} {H : U → V} {u : U}
    (hg : ContDiffAt ℝ 2 G (i u)) (hh : ContDiffAt ℝ 2 H u)
    (hc : G ∘ i =ᶠ[𝓝 u] j ∘ H) (a b : U) :
    fderiv ℝ (fderiv ℝ G) (i u) (i a) (i b) =
      j (fderiv ℝ (fderiv ℝ H) u a b) := by
  have hl := shift_remainder (Z:=⇑i) (x:=u) i.contDiff.contDiffAt hg a b
  have hr := shift_remainder hh (G:=⇑j) j.contDiff.contDiffAt a b
  rw [clm_second_zero,map_zero,sub_zero,i.fderiv,(hc.fderiv (𝕜:=ℝ)).fderiv_eq] at hl
  rw [clm_second_zero,j.fderiv,sub_eq_zero] at hr
  exact hl.symm.trans hr

/-- The remainder lifts even if the second derivative of the input is only
available in the weaker space. Only the base point and first derivatives lift. -/
theorem shift_remainder_lift (i : U →L[ℝ] E) (j : V →L[ℝ] F)
    {Z : P → E} {G : E → F} {H : U → V} {x : P} {u : U}
    (hz : ContDiffAt ℝ 2 Z x) (hg : ContDiffAt ℝ 2 G (Z x))
    (hh : ContDiffAt ℝ 2 H u) (hc : G ∘ i =ᶠ[𝓝 u] j ∘ H)
    (hu : Z x = i u) (a b : P) {v w : U}
    (ha : fderiv ℝ Z x a = i v) (hb : fderiv ℝ Z x b = i w) :
    fderiv ℝ (fderiv ℝ (G ∘ Z)) x a b -
      fderiv ℝ G (Z x) (fderiv ℝ (fderiv ℝ Z) x a b) =
      j (fderiv ℝ (fderiv ℝ H) u v w) := by
  rw [shift_remainder hz hg,ha,hb,hu]
  exact shift_hessian_compatible i j (hu ▸ hg) hh hc v w

/-- Sum over coordinate directions and use the local translation identity
to identify the differentiated output. For two coordinate axes the sums
are the Cartesian label Laplacians at the translation origin. -/
theorem shift_laplacian_lift {ι : Type*} [Fintype ι]
    (i : U →L[ℝ] E) (j : V →L[ℝ] F) {Z : P → E} {Y : P → F}
    {G : E → F} {H : U → V} {x : P} {u : U}
    (hz : ContDiffAt ℝ 2 Z x) (hg : ContDiffAt ℝ 2 G (Z x))
    (hh : ContDiffAt ℝ 2 H u) (hc : G ∘ i =ᶠ[𝓝 u] j ∘ H)
    (hy : Y =ᶠ[𝓝 x] G ∘ Z) (hu : Z x = i u) (a : ι → P) (v : ι → U)
    (ha : ∀ k, fderiv ℝ Z x (a k) = i (v k)) :
    (∑ k, fderiv ℝ (fderiv ℝ Y) x (a k) (a k)) -
      fderiv ℝ G (Z x) (∑ k, fderiv ℝ (fderiv ℝ Z) x (a k) (a k)) =
      j (∑ k, fderiv ℝ (fderiv ℝ H) u (v k) (v k)) := by
  rw [(hy.fderiv (𝕜:=ℝ)).fderiv_eq,map_sum,map_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    shift_remainder_lift i j hz hg hh hc hu _ _ (ha k) (ha k)

end Dust.Spectral
