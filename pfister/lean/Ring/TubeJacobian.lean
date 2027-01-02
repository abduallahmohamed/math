import Ring.ChartFields
noncomputable section
open Dust.Finite Real
open scoped ContDiff
namespace Dust.Spectral
def tubeMap (ε : ℝ) (W : XY → XY) (p : Space) :=
  cylinder ![radiusAt ε W (p 0,p 1), ε * (deform W (p 0,p 1)).2] (p 2)

variable {W : XY → XY}

theorem tubeMap_smooth (hw : BaselineChart W) (ε : ℝ) :
    ContDiff ℝ ∞ (tubeMap ε W) := by
  have hf : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw.smooth
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [tubeMap,cylinder,radiusAt] <;> fun_prop

theorem tubeMap_deriv (hw : BaselineChart W) (ε : ℝ) (p v : Space) :
    fderiv ℝ (tubeMap ε W) p v =
      let d := fderiv ℝ (deform W) (p 0,p 1) (v 0,v 1)
      spin (p 2) ![ε * d.1, radiusAt ε W (p 0,p 1) * v 2, ε * d.2] := by
  let P : Space →L[ℝ] XY := (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let Q : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hf := ((hw.small.forward.differentiable one_ne_zero (P p)).hasFDerivAt.comp p
    P.hasFDerivAt)
  have hr := (hf.fst.const_mul ε).const_add 1
  have hθ := Q.hasFDerivAt (x:=p)
  have ht := ((tubeMap_smooth hw ε).differentiable (by simp) p).hasFDerivAt
  have h (i : Fin 3) := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p ht
  have h0 := (h 0).unique (hr.mul hθ.cos)
  have h1 := (h 1).unique (hr.mul hθ.sin)
  have h2 := (h 2).unique (hf.snd.const_mul ε)
  ext i
  change ((ContinuousLinearMap.proj i).comp (fderiv ℝ (tubeMap ε W) p)) v = _
  fin_cases i
  · refine (DFunLike.congr_fun h0 v).trans ?_
    simp [P,Q,spin,rotation,xy,radiusAt]
    ring
  · refine (DFunLike.congr_fun h1 v).trans ?_
    simp [P,Q,spin,rotation,xy,radiusAt]
    ring
  · refine (DFunLike.congr_fun h2 v).trans ?_
    rfl

theorem tubeMap_det (hw : BaselineChart W) (ε : ℝ) (p : Space) :
    (fderiv ℝ (tubeMap ε W) p).det =
      -(radiusAt ε W (p 0,p 1) * ε^2 * areaAt W (p 0,p 1)) := by
  change LinearMap.det (fderiv ℝ (tubeMap ε W) p).toLinearMap = _
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply,tubeMap_deriv hw,spin,rotation,xy,areaAt,det_xy]
  ring_nf
  rw [eq_sub_of_add_eq (cos_sq_add_sin_sq (p 2))]
  ring
end Dust.Spectral
