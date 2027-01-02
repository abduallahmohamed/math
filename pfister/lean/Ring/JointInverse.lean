import Ring.SpatialCanonical
import Ring.SpaceMove
import Mathlib.Analysis.Calculus.ImplicitContDiff

open scoped ContDiff
open Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

/-- At the undeformed slice the spatial derivative is the identity. The
parameter implicit function thus gives the actual global inverse locally. -/
theorem joint_inverse_c2 {s : ℝ} (hs : 3/2 < s-1)
    (hd : ContDiff ℝ 2 (fun p : Motion hs × Space => movedPoint (canonicalChart hs) p.1 p.2))
    (p : Space) :
    ContDiffAt ℝ 2 (fun q : Motion hs × Space =>
      Function.invFun (movedPoint (canonicalChart hs) q.1) q.2) (0,p) := by
  let L := canonicalChart hs
  let z : Motion hs × Space := (0,p)
  let F := fun u : (Motion hs × Space) × Space => movedPoint L u.1.1 u.2 - u.1.2
  have hf : ContDiffAt ℝ 2 F (z,p) :=
    ((hd.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd).contDiffAt
  have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
  have h := (hf.differentiableAt hn).hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) z p)
  have h0 (x : Space) : F (z,x) = x - p := by simp [F,z,movedPoint]
  have d : HasFDerivAt (F ∘ fun x => (z,x)) (ContinuousLinearMap.id ℝ Space) p :=
    ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p).congr_of_eventuallyEq (Eventually.of_forall h0)
  have inv : ((fderiv ℝ F (z,p)).comp
      (ContinuousLinearMap.inr ℝ (Motion hs × Space) Space)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Space, d.unique h⟩
  apply (hf.contDiffAt_implicitFunction hn inv).congr_of_eventuallyEq
  have hr : ∀ᶠ q in 𝓝 z, Function.Bijective (movedPoint L q.1) :=
    (continuousAt_fst.eventually (moved_regular L)).mono fun _ hq => hq.1
  filter_upwards [hr,hf.eventually_apply_implicitFunction hn inv] with q hq he
  rw [h0,sub_self] at he
  exact hq.1 ((Function.rightInverse_invFun hq.2 q.2).trans (sub_eq_zero.mp he).symm)

end Dust.Spectral.Spatial
