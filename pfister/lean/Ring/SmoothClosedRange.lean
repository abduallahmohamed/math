import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The directional difference quotients are all in the closed image.
Pull the derivative back there, preserving the norm of the remainder. -/
private theorem pull_derivative (L : F →ₗᵢ[ℝ] G) {f : E → F} {x : E}
    {A : E →L[ℝ] G} (h : HasFDerivAt (L ∘ f) A x) :
    HasFDerivAt f (fderiv ℝ f x) x ∧ L.toContinuousLinearMap.comp (fderiv ℝ f x) = A := by
  have hr (v : E) : A v ∈ L.range := by
    have hc : IsClosed (L.range : Set G) := L.isometry.isClosedEmbedding.isClosed_range
    have ht : HasDerivAt (fun t : ℝ => L (f (x + t • v))) (A v) 0 := h.hasLineDerivAt v
    apply hc.mem_of_tendsto ht.tendsto_slope
    filter_upwards with t
    rw [slope_def_module]
    exact L.range.smul_mem _ (L.range.sub_mem ⟨_,rfl⟩ ⟨_,rfl⟩)
  let B : E →L[ℝ] F :=
    L.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (A.codRestrict _ hr)
  have he (v : E) : L (B v) = A v :=
    congrArg Subtype.val (L.equivRange.apply_symm_apply (A.codRestrict _ hr v))
  have hb : HasFDerivAt f B x := by
    rw [hasFDerivAt_iff_tendsto] at h ⊢
    simpa only [Function.comp_apply, ← he, ← map_sub, L.norm_map] using h
  rw [hb.fderiv]
  exact ⟨hb,ContinuousLinearMap.ext he⟩

private theorem smooth_closed_range_nat (n : ℕ) (L : F →ₗᵢ[ℝ] G)
    {f : E → F} {x : E} (h : ContDiffAt ℝ n (L ∘ f) x) : ContDiffAt ℝ n f x := by
  induction n generalizing F G with
  | zero =>
    simp only [Nat.cast_zero, contDiffAt_zero] at h ⊢
    obtain ⟨u,hu,hd⟩ := h
    exact ⟨u,hu,L.isometry.isClosedEmbedding.isInducing.continuousOn_iff.mpr hd⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt] at h ⊢
    obtain ⟨A,⟨u,hu,ha⟩,hc⟩ := h
    refine ⟨fderiv ℝ f,⟨u,hu,fun y hy => (pull_derivative L (ha y hy)).1⟩,?_⟩
    let M : (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G) := L.postcomp
    apply ih M
    apply hc.congr_of_eventuallyEq
    filter_upwards [hu] with y hy
    exact (pull_derivative L (ha y hy)).2

theorem smooth_closed_range (L : F →ₗᵢ[ℝ] G) {f : E → F} {x : E}
    (h : ContDiffAt ℝ ∞ (L ∘ f) x) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun n => smooth_closed_range_nat n L (contDiffAt_infty.mp h n)

end Dust.Spectral.Spatial
