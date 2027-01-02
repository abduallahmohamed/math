import Ring.RepCfour

open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

theorem newton_four {s : ℝ} (hs : 3/2 < s-1) (ha : 3/2 < s-4) :
    ∀ᶠ u in 𝓝 (0 : Motion hs),
      ContDiff ℝ 4 (Function.invFun (movedPoint (canonicalChart hs) u)) →
      ∀ b : sourceSpace hs,
        ContDiff ℝ 4 (physicalNewton (movingDensity (canonicalChart hs) u b.val.1)) := by
  let L := canonicalChart hs
  filter_upwards [gradientSolve_eq hs, moved_regular L, moving_physical L] with u hu hr hp
  intro hi b
  let P := movedPoint L u
  let f := physicalNewton (movingDensity L u b.val.1)
  have hg (i : Fin 3) : ContDiff ℝ 3 (partialD i.succ f) := by
    have eq : scalar (show 3/2 < s by linarith) (gradientSolve hs (u,b) i) ∘
        Function.invFun P = partialD i.succ f := by
      funext y
      simp only [Function.comp_apply,scalar,hu b i,Complex.ofReal_re]
      change partialD i.succ f (P (Function.invFun P y)) = partialD i.succ f y
      exact congrArg (partialD i.succ f) (Function.rightInverse_invFun hr.1.surjective y)
    rw [← eq]
    have ht : 3/2 < s - (↑(3 : ℕ) : ℝ) := by norm_num; linarith
    simpa using (scalar_contDiff (n := 3) ht (gradientSolve hs (u,b) i)).comp
      (hi.of_le (by norm_num))
  change ContDiff ℝ 4 f
  rw [show (4 : ℕ∞ω) = 3 + 1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨(hp b.val.1).1.differentiable one_ne_zero,by simp,?_⟩
  have he : fderiv ℝ f = fun x => ∑ i : Fin 3, partialD i.succ f x •
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) := by
    funext x
    ext v
    rw [direction_spatial]
    simp [Fin.sum_univ_three,mul_comm]
  rw [he]
  simp only [Fin.sum_univ_three]
  fun_prop

end Dust.Spectral.Spatial
