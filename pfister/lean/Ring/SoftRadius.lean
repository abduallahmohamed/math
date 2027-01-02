import Ring.AnnularCorrection

noncomputable section
open Dust.Clock Dust.Finite Real
open scoped ContDiff
namespace Dust.Spectral

/-- A smooth positive radius agreeing with the geometric radius outside the core. -/
def softRad (x : XY) : ℝ :=
  let u := x.1^2 + x.2^2
  √(u + smoothTransition (1 - 9*u) * (1/9 - u))

theorem softRad_pos (x : XY) : 0 < softRad x := by
  let u := x.1^2 + x.2^2
  have hu : 0 ≤ u := by unfold u; positivity
  change 0 < √(u + smoothTransition (1 - 9*u) * (1/9 - u))
  apply Real.sqrt_pos.mpr
  rcases hu.eq_or_lt with hz | hp
  · rw [← hz, smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  by_cases h : u ≤ 1/9
  · exact add_pos_of_pos_of_nonneg hp
      (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr h))
  rw [smoothTransition.zero_of_nonpos (by linarith : 1 - 9*u ≤ 0), zero_mul, add_zero]
  exact hp

theorem softRad_smooth : ContDiff ℝ ∞ softRad := by
  let u := fun x : XY => x.1^2 + x.2^2
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have ht := smoothTransition.contDiff.comp (f := fun x => 1 - 9*u x)
    (show ContDiff ℝ ∞ (fun x => 1 - 9*u x) by fun_prop)
  apply (hu.add (ht.mul (contDiff_const.sub hu : ContDiff ℝ ∞ (fun x => 1/9 - u x)))).sqrt
  intro x
  exact (Real.sqrt_pos.mp (softRad_pos x)).ne'

theorem softRad_eq (x : XY) (hx : 1/3 ≤ rad x) : softRad x = rad x := by
  have h := Real.sq_sqrt (show 0 ≤ x.1^2+x.2^2 by positivity)
  unfold rad at hx ⊢
  have h0 : 1 - 9*(x.1^2+x.2^2) ≤ 0 := by nlinarith
  simp [softRad, smoothTransition.zero_of_nonpos h0]

theorem softRad_le (x : XY) (hx : rad x ≤ 1/3) : softRad x ≤ 1/3 := by
  have h := (Real.sqrt_le_iff.mp hx).2
  let u := x.1^2 + x.2^2
  have hu : u ≤ 1/9 := by unfold u; linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  change u + smoothTransition (1 - 9*u) * (1/9-u) ≤ (1/3:ℝ)^2
  linarith [mul_le_of_le_one_left (sub_nonneg.mpr hu) (smoothTransition.le_one (1-9*u))]

end Dust.Spectral
