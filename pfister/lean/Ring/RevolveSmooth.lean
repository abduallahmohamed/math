import Ring.Revolve

noncomputable section
open Dust.Finite Dust.Clock Real Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral

theorem revolve_smooth {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {F : XY → XY}
    (hf : ContDiff ℝ ∞ F) (ho : ∀ p, 3 < rad p → F p = p) :
    ContDiff ℝ ∞ (revolve ε F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 3 < rad (sectionAt ε x)
  · have hc : Continuous (sectionAt ε) := by unfold sectionAt cylR; fun_prop
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(rad_cont.comp hc).continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact revolve_fixed he.1 (ho _ hy)
  have hn : cylR x ≠ 0 := by
    intro hz
    apply hx
    have h : (sectionAt ε x).1 < -3 := by
      change (cylR x - 1)/ε < -3
      rw [hz,div_lt_iff₀ he.1]
      linarith [he.2]
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 3)).mpr
    nlinarith [sq_nonneg (sectionAt ε x).2]
  have ht : x 0^2+x 1^2 ≠ 0 := by intro h; simp [cylR,h] at hn
  have hr : ContDiffAt ℝ ∞ cylR x := by unfold cylR; fun_prop (disch := exact ht)
  have hs : ContDiffAt ℝ ∞ (sectionAt ε) x := by unfold sectionAt; fun_prop
  have hp : ContDiffAt ℝ ∞ (fun y => F (sectionAt ε y)) x := hf.contDiffAt.comp x hs
  have hm : ContDiffAt ℝ ∞ (fun y => (1 + ε * (F (sectionAt ε y)).1) / cylR y) x :=
    (contDiffAt_const.add (contDiffAt_const.mul hp.fst)).div hr hn
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact hm.mul (show ContDiffAt ℝ ∞ (fun y : Space => y 0) x by fun_prop)
  · exact hm.mul (show ContDiffAt ℝ ∞ (fun y : Space => y 1) x by fun_prop)
  · exact (contDiffAt_const (c:=ε)).mul hp.snd
end Dust.Spectral
