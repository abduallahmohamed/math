import Ring.PhysicalLaplace
import Ring.SpatialHessian
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ}

theorem moving_laplace (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ b : sourceSpace hs,
      spaceLap (physicalNewton (movingDensity (canonicalChart hs) u b.val.1)) =
        movingDensity (canonicalChart hs) u b.val.1 := by
  filter_upwards [moving_decay (canonicalChart hs),gradient_c1 hs] with u hd hg
  intro b
  obtain ⟨hm,C,hc,hw⟩ := hd b.val.1
  exact physical_laplace hc hm hw (hg b)

theorem hessian_trace (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ b : sourceSpace hs,
      (∑ i, hessianSolve hs (u,b) i i) = b.val.2 := by
  filter_upwards [moving_laplace hs,hessianSolve_eq hs,movingDensity_apply (canonicalChart hs)]
    with u hl he hd
  intro b
  apply sobolevEmbed_injective hs
  apply BoundedContinuousFunction.ext
  intro p
  rw [source_rep hs b p,← hd b.val.1 p.ofLp]
  have eq := congrFun (hl b) (movedPoint (canonicalChart hs) u p.ofLp)
  rw [← eq,spaceLap,Complex.ofReal_sum]
  simp only [Fin.sum_univ_three,map_add,add_apply,he]

end Dust.Spectral.Spatial
