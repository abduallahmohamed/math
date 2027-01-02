import Ring.FieldMirror
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion
namespace Dust.Spectral.Spatial

private lemma deform_mirror_law {W : XY → XY} (h : ChartMirror W) (p : XY) :
    deform W (labelMirror p) = labelMirror (deform W p) := by
  have hp : W (labelMirror p) = labelMirror (W p) := h p
  rw [deform,hp,deform,map_add]

theorem mirror_area {W : XY → XY} (h : ChartMirror W) (hd : ContDiff ℝ 1 W) (p : XY) :
    areaAt W (verticalFlip p) = areaAt W p := by
  have hx : Differentiable ℝ (deform W) := differentiable_id.add (hd.differentiable one_ne_zero)
  exact reflect_jac hx (deform_mirror_law h) p

theorem mirror_speed {W : XY → XY} (h : ChartMirror W) (hd : ContDiff ℝ 1 W) (p : XY) :
    sectionVelocity W (verticalFlip p) = reflectFlow (sectionVelocity W p) := by
  have hx : Differentiable ℝ (deform W) := differentiable_id.add (hd.differentiable one_ne_zero)
  have hl := (hx (labelMirror p)).hasFDerivAt.comp p labelMirror.hasFDerivAt
  have hr := labelMirror.hasFDerivAt.comp p (hx p).hasFDerivAt
  rw [show deform W ∘ labelMirror = labelMirror ∘ deform W from funext (deform_mirror_law h)] at hl
  have he := DFunLike.congr_fun (hl.unique hr) (-p.2,p.1)
  simp only [ContinuousLinearMap.comp_apply] at he
  have hv : (-(verticalFlip p).2,(verticalFlip p).1) = -labelMirror (-p.2,p.1) := by
    simp [verticalFlip,labelMirror]
  have hs : speedSq (verticalFlip p) = speedSq p := by simp [speedSq,rad,verticalFlip]
  unfold sectionVelocity
  rw [hv,hs,show verticalFlip p = labelMirror p from rfl,map_neg,he]
  simp [labelMirror,reflectFlow,Prod.smul_mk]

theorem mirror_density (p : XY) : density (verticalFlip p) = density p := by
  simp [density,rad,verticalFlip]

end Dust.Spectral.Spatial
