import Ring.ShapeWitness
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

lemma jetLap_congr {Y Z : XY → E} (he : Y =ᶠ[𝓝 (0:XY)] Z) : jetLap Y = jetLap Z := by
  unfold jetLap
  rw [(he.fderiv (𝕜:=ℝ)).fderiv_eq]

lemma jetLap_sub_linear {Y : XY → E} (hy : ContDiffAt ℝ 2 Y 0) (L : XY →L[ℝ] E) :
    jetLap (fun v => Y v - L v) = jetLap Y := by
  have ht : fderiv ℝ (fun v => Y v - L v) =ᶠ[𝓝 (0:XY)] fun v => fderiv ℝ Y v - L := by
    filter_upwards [hy.eventually (by simp)] with v hv
    exact ((hv.differentiableAt (by norm_num)).hasFDerivAt.sub L.hasFDerivAt).fderiv
  unfold jetLap
  rw [ht.fderiv_eq,fderiv_sub_const]

lemma jetLap_scalar {f : XY → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    jetLap f = labelLap f 0 := by
  have hd := ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h (v : XY) : labelDir v (labelDir v f) 0 =
      fderiv ℝ (fderiv ℝ f) 0 v v := by
    unfold labelDir
    rw [(hd.clm_apply (hasFDerivAt_const v 0)).fderiv]
    simp
  rw [jetLap,Fin.sum_univ_two,xy_axes.1,xy_axes.2,labelLap,h,h]

lemma jetLap_translate (f : XY → ℝ) (x : XY)
    (hf : ContDiffAt ℝ 2 (fun v => f (x+v)) 0) :
    jetLap (fun v => f (x+v)) = labelLap f x := by
  rw [jetLap_scalar hf]
  have ht (g : XY → ℝ) (u : XY) :
      labelDir u (fun v => g (x+v)) = fun v => labelDir u g (x+v) := by
    funext v
    unfold labelDir
    rw [fderiv_comp_add_left]
  simp only [labelLap,ht,add_zero]

theorem jetLap_at {Y : XY → E} (hy : ContDiffAt ℝ 2 Y 0) (P : E →L[ℝ] XY)
    (F : XY → XY) (x : XY) (he : ∀ᶠ v in 𝓝 (0:XY), P (Y v) = F (x+v)) :
    P (jetLap Y) = labelPair 1 F x := by
  have h (L : XY →L[ℝ] ℝ) : L (P (jetLap Y)) = labelLap (fun v => L (F v)) x := by
    have hh : (L.comp P) ∘ Y =ᶠ[𝓝 (0:XY)] fun v => L (F (x+v)) :=
      he.mono fun _ q => congrArg L q
    have hc := ((L.comp P).contDiff.contDiffAt.comp 0 hy).congr_of_eventuallyEq hh.symm
    exact (jetLap_linear (L.comp P) hy).symm.trans
      ((jetLap_congr hh).trans (jetLap_translate (fun v => L (F v)) x hc))
  exact Prod.ext (h (ContinuousLinearMap.fst ℝ ℝ ℝ)) (h (ContinuousLinearMap.snd ℝ ℝ ℝ))
end Dust.Spectral
