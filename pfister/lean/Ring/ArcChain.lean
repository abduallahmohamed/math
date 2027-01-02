import Ring.CollarOrbit

noncomputable section
open Dust.Finite Dust.Clock Metric Set
namespace Dust.Spectral

/-- The boundary circle also admits unique derivatives relative to the disk. -/
lemma arc_uniqueDiff : UniqueDiffOn ℝ (closedRegion 2) := by
  have hd : closedRegion 2 = Finite.xy.symm ⁻¹' closedBall 0 2 := by
    ext p
    simpa using in_disk (Finite.xy.symm p)
  rw [hd]
  apply uniqueDiffOn_convex ((convex_closedBall _ _).linear_preimage
    Finite.xy.symm.toLinearEquiv.toLinearMap)
  refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Finite.xy.symm.continuous.continuousAt.preimage_mem_nhds
  rw [map_zero]
  exact closedBall_mem_nhds _ (by norm_num)

/-- Differentiate the pointwise balance on the closed disk while fixing the
normalizing radius. The collar field is evaluated in physical coordinates. -/
theorem arc_chain {e t r : ℝ} {u w : XY → XY} (hb : NewtonBalance e u t)
    (he : e ∈ Ioc (0:ℝ) (1/24)) (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w)
    (hg : EqOn (turnAccel (deform u)) (fun y => w y - y) (closedRegion 2))
    {x : XY} (hx : x ∈ closedRegion 2) (hr : 3/2 < rad x) :
    (fderiv ℝ (collarAccel e t r u) (deform u x)).comp (fderiv ℝ (deform u) x) =
      fderiv ℝ (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (w y - y))) x := by
  obtain ⟨_,hc⟩ := hb.1
  have hd : DifferentiableAt ℝ (deform u) x :=
    differentiableAt_id.add (hu.differentiable (by norm_num) x)
  have hf := (collarAccel_smooth hc he hx hr t r).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ
      (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (w y - y))) x :=
    (differentiableAt_const ((speedSq (r,0))⁻¹)).smul ((speed_smooth.differentiable (by simp) x).smul
      ((hw.differentiable one_ne_zero x).sub differentiableAt_id))
  have eq : EqOn (collarAccel e t r u ∘ deform u)
      (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (w y - y))) (closedRegion 2) := by
    intro y hy
    have hy' := eq_sub_of_add_eq (hb.everywhere he hu y hy)
    rw [hg hy] at hy'
    exact congrArg (fun v : XY => (speedSq (r,0))⁻¹ • v) hy'.symm
  exact (arc_uniqueDiff x hx).eq (hf.hasFDerivAt.comp x hd.hasFDerivAt).hasFDerivWithinAt
    (hs.hasFDerivAt.hasFDerivWithinAt.congr eq (eq hx))

end Dust.Spectral
