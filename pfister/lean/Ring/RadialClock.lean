import Ring.CoreProfile
import Ring.EquilibriumSpin

open Dust.Finite Dust.Spin Real Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Dust.Clock

def rad (x : XY) := √(x.1^2+x.2^2)

lemma rad_cont : Continuous rad := by unfold rad; fun_prop

lemma radial_smooth {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hc : ∀ r ∈ Icc (0:ℝ) (1/3), v r = v 0) :
    ContDiff ℝ ∞ (fun x => v (rad x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : rad x < 1/3
  · apply (contDiffAt_const (c := v 0)).congr_of_eventuallyEq
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact hc _ ⟨sqrt_nonneg _,hy.le⟩
  have hn : x.1^2+x.2^2 ≠ 0 := by
    intro hz
    simp [rad,hz] at h
  apply hv.contDiffAt.comp x
  unfold rad
  fun_prop (disch := exact hn)

lemma radial_turn {v : ℝ → ℝ} (hv : ContDiff ℝ 1 (fun x => v (rad x))) (x : XY) :
    turnD (fun y => v (rad y)) x = 0 := by
  let c := fun t : ℝ => (cos t*x.1-sin t*x.2, sin t*x.1+cos t*x.2)
  have he : c 0 = x := by simp [c]
  have hd : HasDerivAt c (-x.2,x.1) 0 := by
    simpa [c] using ((((hasDerivAt_cos 0).mul_const x.1).sub
      ((hasDerivAt_sin 0).mul_const x.2)).prodMk
      (((hasDerivAt_sin 0).mul_const x.1).add ((hasDerivAt_cos 0).mul_const x.2)))
  have hrad : (fun y => v (rad y)) ∘ c = fun _ => v (rad x) := by
    funext t
    simp only [Function.comp_apply,rad,c]
    congr 2
    linear_combination (x.1^2+x.2^2) * cos_sq_add_sin_sq t
  have hh := (hv.differentiable one_ne_zero (c 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hrad,he] at hh
  exact hh.unique (hasDerivAt_const _ _)
end Dust.Clock
