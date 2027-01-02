import Ring.FreeMatter
import Ring.ShiftForce
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open Dust.RelMotion
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {δ ε t : ℝ} {W Y V : XY → XY} {wgt : XY → ℝ} {H : Metric}

theorem translated_area {a p : XY}
    (he : deform W =ᶠ[𝓝 a] fun x => deform Y (x+p)) :
    areaAt W a = areaAt Y (a+p) := by
  have hd : fderiv ℝ (fun x => deform Y (x+p)) a = fderiv ℝ (deform Y) (a+p) := by
    rw [fderiv_comp_add_right]
  rw [areaAt,areaAt,he.fderiv_eq (𝕜:=ℝ),hd]

theorem independent_translate (hw : ChartOK W) (hy : ChartOK Y)
    (p : XY) (he : ∀ a, density (a+p) ≠ 0 →
      (deform W =ᶠ[𝓝 a] fun x => deform Y (x+p)) ∧ V a = sectionVelocity Y (a+p))
    (δ ε t : ℝ) (H : Metric) :
    independentMatter δ ε t W V (fun a => density (a+p)) H =
      independentMatter δ ε t Y (sectionVelocity Y) density H := by
  funext x
  let q := sectionAt ε x
  let a := undo W q
  let b := undo Y q
  have ha : deform W a = q := Function.rightInverse_invFun hw.1.2 q
  have hb : deform Y b = q := Function.rightInverse_invFun hy.1.2 q
  by_cases hn : density (a+p) = 0
  · have hz : density b = 0 := by
      by_contra h
      have hg := (he (b-p) (by rwa [sub_add_cancel])).1.self_of_nhds
      dsimp only at hg
      rw [sub_add_cancel,hb] at hg
      have eq := hw.1.1 (ha.trans hg.symm)
      rw [eq,sub_add_cancel] at hn
      exact h hn
    rw [independent_zero _ _ _ _ _ _ _ _ hn,independent_zero _ _ _ _ _ _ _ _ hz]
  obtain ⟨hg,hv⟩ := he a hn
  have eq : b = a+p := hy.1.1 (hb.trans (ha.symm.trans hg.self_of_nhds))
  have ht : undo Y (sectionAt ε x) = a+p := eq
  unfold independentMatter
  rw [ht,show undo W (sectionAt ε x) = a from rfl]
  simp only [onRing,Function.comp_apply,radiusAt,atMeridian,hv,translated_area hg,hg.self_of_nhds]

end Dust.Spectral.Spatial
