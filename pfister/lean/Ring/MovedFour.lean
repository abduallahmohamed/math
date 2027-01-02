import Ring.RepCfour
import Ring.SpatialCanonical
import Ring.MoveTest

open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

theorem moved_forward_four {s : ℝ} (hs : 3/2 < s-1) (ha : 3/2 < s-4)
    (u : Motion hs) : ContDiff ℝ 4 (movedPoint (canonicalChart hs) u) := by
  refine contDiff_id.add (show ContDiff ℝ 4 ((canonicalChart hs).u u) from ?_)
  apply contDiff_pi.mpr
  intro i
  have h : 3/2 < s - ((4 : ℕ) : ℝ) := by simpa using ha
  change ContDiff ℝ 4 (scalar (show 3/2 < s by linarith) (u.val i))
  simpa using scalar_contDiff (n := 4) h (u.val i)

theorem moved_four {s : ℝ} (hs : 3/2 < s-1) (ha : 3/2 < s-4) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ContDiff ℝ 4 (Function.invFun (movedPoint (canonicalChart hs) u)) := by
  let L := canonicalChart hs
  filter_upwards [moved_regular L] with u hu
  have hf := moved_forward_four hs ha u
  have hn : (4 : ℕ∞ω) ≠ 0 := by norm_num
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨x,rfl⟩ := hu.1.surjective y
  let A := (fderiv ℝ (movedPoint L u) x).toLinearMap
  let e := (A.equivOfDetNeZero (hu.2 x).ne').toContinuousLinearEquiv
  have hd : HasFDerivAt (movedPoint L u) (e : Space →L[ℝ] Space) x :=
    (hf.differentiable hn x).hasFDerivAt
  apply (hf.contDiffAt.to_localInverse hd hn).congr_of_eventuallyEq
  filter_upwards [(hf.contDiffAt.hasStrictFDerivAt hd hn).eventually_right_inverse]
    with z hz
  exact hu.1.injective ((Function.rightInverse_invFun hu.1.surjective z).trans hz.symm)

end Dust.Spectral.Spatial
