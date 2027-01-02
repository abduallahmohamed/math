import Ring.FreeGraphInput
import Ring.StateLinear

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

theorem free_graph_derivative {b : ℝ} {hb : 1 < b} (bb : 1 < b-1)
    {M : StateMap hb} {y : ℝ × StateAt hb} {f : FreeArgs bb → DiskVector hb}
    (hm : DifferentiableAt ℝ M y) (hf : ContDiffAt ℝ ∞ f (graphInput bb y.2.1))
    (he : ∀ᶠ z in 𝓝 y.2.1, ∀ x ∈ closedRegion 2,
      vectorValue hb (M (y.1,z,y.2.2)).1.val x =
        speedSq x • (vectorValue hb z.val.2 x - x) + vectorValue hb (f (graphInput bb z)) x) :
    ∀ w : motionGraph hb × ℝ, w.2 = 0 → ∃ v : DiskVector hb,
      (∀ x, rad x < 2 → vectorValue hb v x =
        Real.sqrt (speedSq x) • vectorValue hb (graphVelocity hb w.1) x) ∧
      fderiv ℝ f (graphInput bb y.2.1) (changeShape bb w.1.val.1,v) =
        diskResult hb (stateOutput hb M y w).1 - clockTimes hb w.1.val.2 := by
  rintro ⟨w,t⟩ (ht : t = 0)
  subst t
  refine ⟨fderiv ℝ (freeGraph hb) y.2.1 w,
    fun x hx => freeGraph_deriv hb _ w x ((arc_disk (by norm_num)).mpr hx.le),?_⟩
  let A := (clockTimes hb).comp
    ((ContinuousLinearMap.snd ℝ (DiskVector hb) (DiskVector hb)).comp (motionGraph hb).subtypeL)
  have hs := (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2).comp y.2.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.2.1 y.2.2)
  have hm' := (mirrorDisk hb).subtypeL.hasFDerivAt.comp y.2.1
    (hm.hasFDerivAt.comp y.2.1 hs).fst
  have hf' := (hf.differentiableAt (by simp)).hasFDerivAt.comp y.2.1
    ((graphInput_smooth bb).differentiable (by simp) y.2.1).hasFDerivAt
  change fderiv ℝ f (graphInput bb y.2.1)
    (changeShape bb w.val.1,fderiv ℝ (freeGraph hb) y.2.1 w) = _
  rw [← graphInput_deriv bb y.2.1 w]
  apply vectorValue_ext
  intro x hx
  let V := vectorAtPoint hb x
  have left := V.hasFDerivAt.comp y.2.1 hm'
  have right := ((V.hasFDerivAt.comp y.2.1 A.hasFDerivAt).sub_const
    (speedSq x • x)).add (V.hasFDerivAt.comp y.2.1 hf')
  have eq := left.unique (right.congr_of_eventuallyEq (by
    filter_upwards [he] with z hz
    change vectorValue hb (M (y.1,z,y.2.2)).1.val x =
      vectorValue hb (clockTimes hb z.val.2) x - speedSq x • x +
      vectorValue hb (f (graphInput bb z)) x
    rw [hz x hx,clockTimes_apply hb _ hx,smul_sub]))
  change V _ = V (_ - _)
  rw [map_sub]
  apply eq_sub_of_add_eq'
  exact (DFunLike.congr_fun eq w).symm

end Dust.Spectral.Spatial
