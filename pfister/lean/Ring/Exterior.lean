import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
open Filter Set Topology

namespace Dust.Exterior

private theorem constant {f : ℝ → ℝ}
    (hd : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ f x)
    (hz : ∀ x ∈ Ioi (1 : ℝ), deriv f x = 0)
    (x : ℝ) (hx : 1 ≤ x) : f x = f 1 := by
  rcases hx.eq_or_lt with e | h
  · rw [e]
  obtain ⟨r, hr, slope⟩ := exists_deriv_eq_slope f h
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1.le).differentiableWithinAt)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (slope.symm.trans (hz r hr.1))).resolve_right
    (sub_ne_zero.mpr h.ne'))

/-- A decaying harmonic mode satisfies the Robin matching condition at the
unit circle. No derivative decay at infinity is assumed. The two conserved
quantities recover the coefficients of the growing and decaying branches. -/
theorem profile {n : ℕ} {u : ℝ → ℝ} (hn : 1 ≤ n)
    (du : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ u x)
    (ddu : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ (deriv u) x)
    (harmonic : ∀ x ∈ Ioi (1 : ℝ), x^2 * deriv (deriv u) x + x * deriv u x -
      (n : ℝ)^2 * u x = 0)
    (decay : Tendsto u atTop (𝓝 0)) :
    (∀ x ∈ Ici (1 : ℝ), x * deriv u x + (n : ℝ) * u x = 0) ∧
    (∀ x ∈ Ici (1 : ℝ), u x = u 1 / x^n) := by
  let A := fun x => (x * deriv u x + (n : ℝ) * u x) / x^n
  let B := fun x => (x * deriv u x - (n : ℝ) * u x) * x^n
  have dA (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivAt A (((1 * deriv u x + x * deriv (deriv u) x + (n : ℝ) * deriv u x) * x^n -
          (x * deriv u x + (n : ℝ) * u x) * ((n : ℝ) * x^(n-1) * 1)) / (x^n)^2) x := by
    have h : 0 < x := lt_of_lt_of_le one_pos hx
    exact (((hasDerivAt_id' x).mul (ddu x hx).hasDerivAt).add
      ((du x hx).hasDerivAt.const_mul (n : ℝ))).div ((hasDerivAt_id' x).pow n)
      (pow_ne_zero n h.ne')
  have dB (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivAt B ((1 * deriv u x + x * deriv (deriv u) x - (n : ℝ) * deriv u x) * x^n +
        (x * deriv u x - (n : ℝ) * u x) * ((n : ℝ) * x^(n-1) * 1)) x := by
    exact (((hasDerivAt_id' x).mul (ddu x hx).hasDerivAt).sub
      ((du x hx).hasDerivAt.const_mul (n : ℝ))).mul ((hasDerivAt_id' x).pow n)
  have hpow (x : ℝ) : x ^ n = x ^ (n-1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have Aeq := constant (f := A) (fun x hx => (dA x hx).differentiableAt) (by
    intro x hx
    rw [(dA x (mem_Ici.mpr (mem_Ioi.mp hx).le)).deriv, hpow x]
    apply div_eq_zero_iff.mpr
    left
    linear_combination x ^ (n-1) * harmonic x hx)
  have Beq := constant (f := B) (fun x hx => (dB x hx).differentiableAt) (by
    intro x hx
    rw [(dB x (mem_Ici.mpr (mem_Ioi.mp hx).le)).deriv, hpow x]
    linear_combination x ^ (n-1) * harmonic x hx)
  have grow : Tendsto (fun x : ℝ => x ^ n) atTop atTop :=
    tendsto_pow_atTop (by omega)
  have elim : A 1 = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := A 1))
      (show Tendsto (fun x => ((2 * (n : ℝ)) * u x + B 1 / x^n) / x^n)
        atTop (𝓝 0) from (((decay.const_mul (2 * (n : ℝ))).add
          ((tendsto_const_nhds (x := B 1)).div_atTop grow)).div_atTop grow)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [← Aeq x hx, ← Beq x hx]
    have pos : 0 < x := one_pos.trans_le hx
    unfold A B
    field_simp
    ring
  have eq (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      x * deriv u x + (n : ℝ) * u x = 0 := by
    have h : 0 < x := one_pos.trans_le hx
    exact (div_eq_zero_iff.mp ((Aeq x hx).trans elim)).resolve_right (pow_ne_zero n h.ne')
  refine ⟨eq, ?_⟩
  intro x hx
  have h : 0 < x := one_pos.trans_le hx
  have e := Beq x hx
  simp only [B, one_pow, mul_one] at e
  apply (eq_div_iff (pow_ne_zero n h.ne')).mpr
  have nz : 2 * (n : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ nz
  linear_combination x^n * eq x hx - eq 1 (mem_Ici.mpr le_rfl) - e

/-- Decay and the exterior equation imply the interior matching condition. -/
theorem robin {n : ℕ} {u : ℝ → ℝ} (hn : 1 ≤ n)
    (du : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ u x)
    (ddu : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ (deriv u) x)
    (harmonic : ∀ x ∈ Ioi (1 : ℝ), x^2 * deriv (deriv u) x + x * deriv u x -
      (n : ℝ)^2 * u x = 0)
    (decay : Tendsto u atTop (𝓝 0)) : deriv u 1 + (n : ℝ) * u 1 = 0 := by
  simpa using (profile hn du ddu harmonic decay).1 1 (mem_Ici.mpr le_rfl)

/-- Vanishing boundary data force both potential and gradient to vanish in vacuum. -/
theorem zero_of_boundary_zero {n : ℕ} {u : ℝ → ℝ} (hn : 1 ≤ n)
    (du : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ u x)
    (ddu : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ (deriv u) x)
    (harmonic : ∀ x ∈ Ioi (1 : ℝ), x^2 * deriv (deriv u) x + x * deriv u x -
      (n : ℝ)^2 * u x = 0)
    (decay : Tendsto u atTop (𝓝 0))
    (zero : u 1 = 0) : ∀ x ∈ Ici (1 : ℝ), u x = 0 ∧ deriv u x = 0 := by
  obtain ⟨eq, formula⟩ := profile hn du ddu harmonic decay
  intro x hx
  have ux := formula x hx
  rw [zero, zero_div] at ux
  have h := eq x hx
  rw [ux, mul_zero, add_zero] at h
  exact ⟨ux, (mul_eq_zero.mp h).resolve_left (one_pos.trans_le hx).ne'⟩

/-- The spare vacuum annulus introduces no new kernel. With nonzero
translation kept, its potential is the corresponding decaying dipole. -/
theorem annulus {n : ℕ} {u f d : ℝ → ℝ} {M : ℝ} (hn : 1 ≤ n)
    (du : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ u x)
    (ddu : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ (deriv u) x)
    (harmonic : ∀ x ∈ Ioi (1 : ℝ), x^2 * deriv (deriv u) x + x * deriv u x -
      (n : ℝ)^2 * u x = 0)
    (decay : Tendsto u atTop (𝓝 0))
    (hM : 0 < M)
    (edge : u 1 = -M * (if n = 1 then f 1 else 0))
    (row₁ : ∀ r ∈ Ioo (1 : ℝ) 2, (0 - (2 + (n : ℝ)^2) * M) * f r -
      2 * n * M * d r + r^2 * deriv u r = 0)
    (row₂ : ∀ r ∈ Ioo (1 : ℝ) 2,
      -2 * n * M * f r - (n : ℝ)^2 * M * d r - n * r * u r = 0) :
    ∀ r ∈ Ioo (1 : ℝ) 2, f r = (if n = 1 then f 1 else 0) ∧ d r = -f r := by
  obtain ⟨eq, formula⟩ := profile hn du ddu harmonic decay
  intro r hr
  have hr' : r ∈ Ici (1 : ℝ) := hr.1.le
  have h := formula r hr'
  rw [edge] at h
  have e := eq r hr'
  have a := row₁ r hr
  have b := row₂ r hr
  by_cases h1 : n = 1
  · subst n
    norm_num at a b h e ⊢
    have k := (eq_div_iff (one_pos.trans hr.1).ne').mp h
    constructor
    · apply mul_left_cancel₀ hM.ne'
      linear_combination a - 2 * b - r * e - k
    · apply mul_left_cancel₀ hM.ne'
      linear_combination -a + b + r * e
  · rw [ite_eq_right h1] at h ⊢
    simp only [mul_zero, zero_div] at h
    have np : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have nz : (n : ℝ) ≠ 0 := by linarith
    have sq : 2 - (n : ℝ)^2 ≠ 0 := by nlinarith
    have fr : f r = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero nz sq) hM.ne')
      linear_combination (n : ℝ) * a - 2 * b - n * r * e -
        (n : ℝ) * (2 - (n : ℝ)) * r * h
    refine ⟨fr, ?_⟩
    rw [fr, neg_zero]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nz) hM.ne')
    rw [fr, h] at b
    linear_combination -b

end Dust.Exterior
#print axioms Dust.Exterior.robin
#print axioms Dust.Exterior.zero_of_boundary_zero
#print axioms Dust.Exterior.annulus
