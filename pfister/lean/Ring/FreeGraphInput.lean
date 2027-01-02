import Ring.FreeGraph
import Ring.FreeTrace

noncomputable section
open Dust.Finite Dust.Clock Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {a b : ℝ}

def graphInput (bb : 1 < b-1) (z : motionGraph (show 1 < b by linarith)) : FreeArgs bb :=
  ((z.val.1,diskDensity bb),freeGraph _ z)

theorem graphInput_smooth (bb : 1 < b-1) : ContDiff ℝ ∞ (graphInput bb) := by
  let h : 1 < b := by linarith
  exact ((motionGraph h).subtypeL.contDiff.fst.prodMk contDiff_const).prodMk
    (freeGraph_smooth h)

theorem graphInput_deriv (bb : 1 < b-1) (z w : motionGraph (show 1 < b by linarith)) :
    fderiv ℝ (graphInput bb) z w =
      (changeShape bb w.val.1, fderiv ℝ (freeGraph (by linarith : 1 < b)) z w) := by
  let h : 1 < b := by linarith
  let P := (changeShape bb).comp
    ((ContinuousLinearMap.fst ℝ (DiskVector h) (DiskVector h)).comp (motionGraph h).subtypeL)
  have hd : HasFDerivAt (fun y : motionGraph h => (graphInput bb y).1) P z := by
    refine (P.hasFDerivAt.const_add (referenceInput bb)).congr_of_eventuallyEq ?_
    apply Filter.Eventually.of_forall
    intro y
    exact Prod.ext (zero_add _).symm (add_zero _).symm
  have hv := ((freeGraph_smooth h).differentiable (by simp) z).hasFDerivAt
  exact DFunLike.congr_fun (hd.prodMk hv).fderiv w

theorem graphInput_trace (bb : 1 < b-1) (hs : 1 < b-2)
    (z : motionGraph (show 1 < b by linarith)) {U : XY → XY}
    (hd : ContDiff ℝ 1 (deform U))
    (he : EqOn U (vectorValue _ z.val.1) (closedRegion 2)) :
    FreeTrace bb U 0 (graphInput bb z) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [add_zero]
    exact congrArg (x + ·) (he hx).symm
  · intro x
    rw [add_zero]
    exact congrFun (diskDensity_eq bb) x
  · intro x hx
    rw [add_zero]
    exact freeGraph_agree hs z hd he x hx

theorem graphInput_lower (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) (hs : 1 < b-2)
    (z : motionGraph (show 1 < a by linarith)) :
    freeLower ba bb h (graphInput ba z) =
      graphInput bb (lowerGraph (by linarith : 1 < a) (by linarith : 1 < b) h z) := by
  let ha : 1 < a := by linarith
  let hb : 1 < b := by linarith
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change lowerWeight ba bb (by linarith) (diskDensity ba) = diskDensity bb
    apply weight_ext
    rw [lower_weight_value,diskDensity_eq,diskDensity_eq]
  let U := vectorValue ha z.val.1
  have hu : ContDiff ℝ 1 U :=
    (arc_eval ha (by linarith)).comp (f:=fun x : XY => (z.val.1,x))
      (contDiff_const.prodMk contDiff_id)
  have hd : ContDiff ℝ 1 (deform U) := contDiff_id.add hu
  have he : EqOn U (vectorValue hb (lowerGraph ha hb h z).val.1) (closedRegion 2) :=
    fun _ hx => (lowerVector_value ha hb h z.val.1 hx).symm
  change lowerVector ha hb h (freeGraph ha z) = freeGraph hb (lowerGraph ha hb h z)
  apply vectorValue_ext
  intro x hx
  rw [lowerVector_value ha hb h _ hx,freeGraph_agree hs _ hd he x hx]
  exact freeGraph_agree (by linarith) z hd (fun _ _ => rfl) x hx

end Dust.Spectral.Spatial
