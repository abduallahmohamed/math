import Ring.OrbitKick

noncomputable section
open Dust.Finite Dust.Clock Set Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem orbit_input_c1 {W : XY → XY} (hu : ContDiff ℝ 2 W) (r : ℝ) :
    ContDiff ℝ 1 (orbitInput r W) := by
  have hx : ContDiff ℝ 2 (deform W) := contDiff_id.add hu
  have hs : ContDiff ℝ 1 (fun a => √(speedSq a)) :=
    (speed_smooth.sqrt (fun a => (clock_positive a).ne')).of_le (by simp)
  have hv : ContDiff ℝ 1 (sectionVelocity W) :=
    hs.smul ((hx.fderiv_right (by norm_num)).clm_apply (contDiff_snd.neg.prodMk contDiff_fst))
  exact (hx.of_le (by norm_num)).prodMk ((contDiff_const (c := (√(speedSq (r,0)))⁻¹)).smul hv)

/-- Differentiate balance in label coordinates with the normalizing radius
fixed. The orbit input varies in both its position and velocity slots. -/
theorem orbit_chain {δ ε t r : ℝ} {U : Metric} {W w : XY → XY} {p : XY}
    (hb : ∀ q ∈ closedRegion 2, regularMotion δ ε t W U q = 0)
    (hu : ContDiff ℝ 2 W) (hw : ContDiff ℝ 1 w)
    (hg : EqOn (turnAccel (deform W)) (fun y => w y - y) (closedRegion 2))
    (hp : p ∈ closedRegion 2)
    (hf : DifferentiableAt ℝ (orbitField δ ε t U r) (orbitInput r W p)) :
    let F := orbitField δ ε t U r
    let D := (ContinuousLinearMap.snd ℝ XY XY).comp (fderiv ℝ F (orbitInput r W p))
    D.comp (fderiv ℝ (orbitInput r W) p) =
      fderiv ℝ (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (w y - y))) p := by
  intro F D
  have hd := (orbit_input_c1 hu r).differentiable one_ne_zero p
  have hs : DifferentiableAt ℝ
      (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (w y - y))) p :=
    (differentiableAt_const ((speedSq (r,0))⁻¹)).smul ((speed_smooth.differentiable (by simp) p).smul
      ((hw.differentiable one_ne_zero p).sub differentiableAt_id))
  have eq : EqOn (fun y => (F (orbitInput r W y)).2)
      (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (w y - y))) (closedRegion 2) := by
    intro y hy
    have h := hb y hy
    dsimp only [regularMotion] at h
    rw [hg hy] at h
    have e := congrArg (fun v : XY => (speedSq (r,0))⁻¹ • v) (eq_neg_of_add_eq_zero_left h)
    rw [smul_neg,← neg_smul] at e
    dsimp only [F,orbitField,orbitInput]
    rw [smul_inv_smul₀ (sqrt_pos.mpr (clock_positive (r,0))).ne']
    exact e.symm
  exact (arc_uniqueDiff p hp).eq (hf.hasFDerivAt.snd.comp p hd.hasFDerivAt).hasFDerivWithinAt
    (hs.hasFDerivAt.hasFDerivWithinAt.congr eq (eq hp))

end Dust.Spectral
