import Ring.SpatialPoisson
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ}

theorem c2_of_gradient {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ∀ i : Fin 3, ContDiff ℝ 1 (partialD i.succ f)) : ContDiff ℝ 2 f := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨hf.differentiable one_ne_zero,by simp,?_⟩
  have he : fderiv ℝ f = fun x => ∑ i : Fin 3, partialD i.succ f x •
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) := by
    funext x
    ext v
    rw [direction_spatial]
    simp [Fin.sum_univ_three,mul_comm]
  rw [he]
  simp only [Fin.sum_univ_three]
  fun_prop

theorem classical_poisson (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ b : sourceSpace hs,
      let f := movingDensity (canonicalChart hs) u b.val.1
      ContDiff ℝ 2 (physicalNewton f) ∧ spaceLap (physicalNewton f) = f := by
  filter_upwards [moving_physical (canonicalChart hs),gradient_c1 hs,moving_laplace hs]
    with u hp hg hl
  intro b
  exact ⟨c2_of_gradient (hp b.val.1).1 (hg b),hl b⟩

end Dust.Spectral.Spatial
