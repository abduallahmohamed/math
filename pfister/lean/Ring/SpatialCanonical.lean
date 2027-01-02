import Ring.SpatialDisplace
import Ring.SpatialSourceSpace
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ}

abbrev Motion (hs : 3/2 < s-1) := realVec (show 3/2 < s by linarith)

def canonicalChart (hs : 3/2 < s-1) : SpaceChange (Motion hs) where
  u := chartDisplace (show 3/2 < s by linarith)
  smooth := chartDisplace_c1 hs
  cost := chartCost hs
  nonneg := chartCost_nonneg hs
  bound u x := by
    have hn := chartCost_nonneg hs
    let h : 3/2 < s := by linarith
    have he : HasFDerivAt (chartDisplace h u)
        (ContinuousLinearMap.pi fun i => fderiv ℝ (scalar h (u.val i)) x) x :=
      hasFDerivAt_pi.mpr fun i => ((scalar_c1 hs (u.val i)).differentiable one_ne_zero x).hasFDerivAt
    rw [he.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    exact (scalar_bound hs (u.val i) x v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_le_pi_norm u.val i) hn)
        (norm_nonneg _))

def gradientSolve (hs : 3/2 < s-1) (p : Motion hs × sourceSpace hs) :=
  forceHs hs (canonicalChart hs) (Motion hs).subtypeL (p.1,p.2.val)

theorem gradientSolve_smooth (hs : 3/2 < s-1) (b : sourceSpace hs) :
    ContDiffAt ℝ ∞ (gradientSolve hs) (0,b) := by
  let T := (ContinuousLinearMap.id ℝ (Motion hs)).prodMap (sourceSpace hs).subtypeL
  have ht : ContDiff ℝ ∞ T := by fun_prop
  exact (forceHs_smooth hs (canonicalChart hs) (Motion hs).subtypeL b.val.1 b.val.2).comp
    (f := T) (0,b) ht.contDiffAt

theorem gradientSolve_eq (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ (b : sourceSpace hs) (k : Fin 3) (p : Domain),
      sobolevEmbed (show 3/2 < s by linarith) (gradientSolve hs (u,b) k) p =
        (pulledGrad (canonicalChart hs) u b.val.1 k p.ofLp : ℂ) := by
  have h := forceHs_eq hs (canonicalChart hs) (Motion hs).subtypeL
    (fun u i p => real_values _ u i p)
  filter_upwards [h] with u hu
  intro b
  exact hu b.val.1 b.val.2 (source_rep hs b)

end Dust.Spectral.Spatial
