import Ring.RevolveSpin
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
noncomputable section
open Dust.Finite Dust.Clock Real Set
namespace Dust.Spectral

lemma section_radius {ε : ℝ} (he : 0 < ε) (x : Space) :
    1 + ε * (sectionAt ε x).1 = cylR x := by
  change 1 + ε * ((cylR x - 1)/ε) = _
  field_simp
  ring

lemma scaled_positive {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {p : XY}
    (hp : rad p ≤ 3) : 0 < 1 + ε * p.1 := by
  have h := sq_sqrt (show 0 ≤ p.1^2+p.2^2 by positivity)
  change rad p ^ 2 = _ at h
  have hn : 0 ≤ rad p := sqrt_nonneg _
  have hb : -3 ≤ p.1 := by nlinarith [sq_nonneg p.2]
  nlinarith [he.1,he.2]

lemma inside_of_fixed {F : XY → XY} (hi : Function.Injective F)
    (ho : ∀ p, 3 < rad p → F p = p) {p : XY} (hp : rad p ≤ 3) :
    rad (F p) ≤ 3 := by
  by_contra! h
  exact h.not_ge (by rw [hi (ho (F p) h)]; exact hp)

lemma section_cylinder {ε : ℝ} (he : 0 < ε) (x : Space) :
    ∃ θ, cylinder ![1 + ε * (sectionAt ε x).1, ε * (sectionAt ε x).2] θ = x := by
  let z : ℂ := ⟨x 0,x 1⟩
  have hz : cylR x = ‖z‖ := by simp [cylR,Complex.norm_def,Complex.normSq_apply,z,sq]
  refine ⟨z.arg,?_⟩
  rw [section_radius he,hz]
  ext i
  fin_cases i
  · exact Complex.norm_mul_cos_arg z
  · exact Complex.norm_mul_sin_arg z
  · exact mul_div_cancel₀ _ he.ne'

theorem revolve_left {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {F G : XY → XY}
    (hl : Function.LeftInverse G F) (ho : ∀ p, 3 < rad p → F p = p) :
    Function.LeftInverse (revolve ε G) (revolve ε F) := by
  intro x
  by_cases h : 3 < rad (sectionAt ε x)
  · rw [revolve_fixed he.1 (ho _ h)]
    apply revolve_fixed he.1
    simpa only [ho _ h] using hl (sectionAt ε x)
  have hx := scaled_positive he (le_of_not_gt h)
  have hp := scaled_positive he (inside_of_fixed hl.injective ho (le_of_not_gt h))
  obtain ⟨θ,hθ⟩ := section_cylinder he.1 x
  exact (congrArg (revolve ε G ∘ revolve ε F) hθ.symm).trans (by
    rw [Function.comp_apply,revolve_cylinder he.1 F _ hx,revolve_cylinder he.1 G _ hp,hl,hθ])
end Dust.Spectral
