import Ring.Reduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A bounded Cartesian displacement rules out the singular radial branch.
No derivative or even value of the potential at the origin is needed. -/

noncomputable section
namespace Dust.Reduction.System
open Set Real

variable {n : ℕ} {m q u f d g h α : ℝ → ℝ}
variable (s : System n m q u f d g h α)
include s

theorem scaled_branch (r : ℝ) (hr : r ∈ Ioc 0 1) :
    r * (h r - (n - 2 : ℝ) * g r) = -(n : ℝ) * (f r + d r) := by
  rw [s.radial r hr]
  linear_combination s.angular r hr

/-- In the core the square of r times the bad branch obeys the same
singular ODE at frequency 2n. -/
theorem scaled_ode {r : ℝ} (hr : r ∈ Ioo 0 1) (flat : α r = 2) (hn : 2 ≤ (n : ℝ)) :
    r * deriv (fun x => (x * (h x - (n - 2 : ℝ) * g x))^2) r =
      -(2 * (n : ℝ) + 2) * (r * (h r - (n - 2 : ℝ) * g r))^2 := by
  have gd := (s.gd.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hd := (s.hd.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have e := s.dg r hr
  have k : (n : ℝ)^2 - 2 ≠ 0 := by nlinarith
  rw [flat, show 2 + (n : ℝ)^2 - 4 = (n : ℝ)^2 - 2 by ring, div_self k] at e
  have b := s.dh r hr
  rw [flat] at b
  rw [(((hasDerivAt_id' r).fun_mul (hd.fun_sub (gd.const_mul (n - 2 : ℝ)))).fun_pow 2).deriv]
  linear_combination 2 * r^2 * (h r - (n - 2 : ℝ) * g r) * b -
    2 * r^2 * (h r - (n - 2 : ℝ) * g r) * (n - 2 : ℝ) * e

theorem regular_center (mc : ContinuousOn m (Icc 0 1)) (mz : m 0 = 0)
    {a : ℝ} (ha : a ≤ 1) (flat : ∀ x ∈ Ioo 0 a, q x = q 0)
    {z : ℝ → ℝ} (cont : ContinuousOn z (Icc 0 a)) (disp : ∀ x ∈ Ioc 0 a, f x + d x = z x)
    (hne : n ≠ 1) (r : ℝ) (hr : r ∈ Ioc 0 a) :
    h r = (n - 2 : ℝ) * g r := by
  have hn : 2 ≤ (n : ℝ) := by
    have hpos := s.freq
    exact_mod_cast (show 2 ≤ n by omega)
  have hr1 := hr.2.trans ha
  let Q : ℝ → ℝ := fun x => (x * (h x - (n - 2 : ℝ) * g x))^2
  have qc : ContinuousOn Q (Ioc 0 r) :=
    ((continuousOn_id.mul (s.hc.sub (continuousOn_const.mul s.gc))).pow 2).mono
      (Ioc_subset_Ioc le_rfl hr1)
  have qd : DifferentiableOn ℝ Q (Ioo 0 r) :=
    ((differentiableOn_id.mul (s.hd.sub (s.gd.const_mul (n - 2 : ℝ)))).pow 2).mono
      (Ioo_subset_Ioo le_rfl hr1)
  have fb : ContinuousOn (fun x => ((-(n : ℝ) * z x)^2)^2) (Icc 0 a) :=
    ((continuousOn_const.mul cont).pow 2).pow 2
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image fb
  have bound : ∃ M : ℝ, ∀ x ∈ Ioc 0 r, (Q x)^2 ≤ M := by
    refine ⟨M, fun x hx => ?_⟩
    have xa : x ∈ Ioc 0 a := ⟨hx.1, hx.2.trans hr.2⟩
    unfold Q
    rw [s.scaled_branch x ⟨hx.1, hx.2.trans hr1⟩, disp x xa]
    exact hM (mem_image_of_mem _ (Ioc_subset_Icc_self xa))
  have e := Modes.singular_branch_zero (n := 2 * n) hr.1 (by linarith) qc qd bound
    (fun x hx => s.scaled_ode ⟨hx.1, hx.2.trans_le hr1⟩
      (s.core mc mz ha flat x ⟨hx.1, hx.2.trans_le hr.2⟩) hn)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp e)).resolve_left hr.1.ne')

/-- Resolve the singular center from the Cartesian vector on only two
rays. In particular, there is no compatibility assumption on f 0 or d 0.
Z r θ denotes the two Cartesian components at polar position (r,θ). -/
theorem cartesian_bound (mc : ContinuousOn m (Icc 0 1)) (mz : m 0 = 0)
    {a : ℝ} (ha : a ≤ 1) (flat : ∀ x ∈ Ioo 0 a, q x = q 0)
    {Z : ℝ → ℝ → ℝ × ℝ}
    (cont : ∀ θ : ℝ, ContinuousOn (fun r => Z r θ) (Icc 0 a))
    (mode : ∀ r ∈ Ioc 0 a, ∀ θ : ℝ,
      Z r θ = (cos θ * (f r * cos (n * θ)) - sin θ * (d r * sin (n * θ)),
               sin θ * (f r * cos (n * θ)) + cos θ * (d r * sin (n * θ))))
    (hne : n ≠ 1) :
    ∃ M : ℝ, ∀ r ∈ Ioc 0 a, (h r - (n - 2 : ℝ) * g r)^2 ≤ M := by
  let t : ℝ := π / 2 / n
  have np : 0 < (n : ℝ) := by exact_mod_cast s.freq
  have et : n * t = π / 2 := by unfold t; field_simp
  let z := fun r => (Z r 0).1 + (cos t * (Z r t).2 - sin t * (Z r t).1)
  have zc : ContinuousOn z (Icc 0 a) := (cont 0).fst.add
    ((continuousOn_const.mul (cont t).snd).sub (continuousOn_const.mul (cont t).fst))
  have ze : ∀ r ∈ Ioc 0 a, f r + d r = z r := by
    intro r hr
    simp [z, mode r hr, et]
    linear_combination -(d r) * sin_sq_add_cos_sq t
  refine ⟨0, fun r hr => ?_⟩
  rw [s.regular_center mc mz ha flat zc ze hne r hr, sub_self]
  norm_num

open Filter Topology

/-- A nonzero angular mode satisfying the radial equations and represented by
a continuous Cartesian displacement on the closed unit disk is a translation
at frequency one, and identically zero at every higher frequency. -/
theorem cartesian_kernel (mc : ContinuousOn m (Icc 0 1)) (mz : m 0 = 0)
    (mono : AntitoneOn q (Icc 0 1)) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (flat : ∀ x ∈ Ioo 0 a, q x = q 0)
    {Z : ℝ × ℝ → ℝ × ℝ}
    (cont : ContinuousOn Z {p | p.1^2 + p.2^2 ≤ 1})
    (mode : ∀ r ∈ Ioc 0 a, ∀ θ : ℝ,
      Z (r * cos θ, r * sin θ) =
        (cos θ * (f r * cos (n * θ)) - sin θ * (d r * sin (n * θ)),
         sin θ * (f r * cos (n * θ)) + cos θ * (d r * sin (n * θ))))
    (du : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ u x)
    (ddu : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ (deriv u) x)
    (harmonic : ∀ x ∈ Ioi (1 : ℝ), x^2 * deriv (deriv u) x + x * deriv u x -
      (n : ℝ)^2 * u x = 0)
    (decay : Tendsto u atTop (𝓝 0))
    (row₁ : ∀ r ∈ Ioo (1 : ℝ) 2, (0 - (2 + (n : ℝ)^2) * m 1) * f r -
      2 * n * m 1 * d r + r^2 * deriv u r = 0)
    (row₂ : ∀ r ∈ Ioo (1 : ℝ) 2,
      -2 * n * m 1 * f r - (n : ℝ)^2 * m 1 * d r - n * r * u r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) 2, f r = (if n = 1 then f 1 else 0) ∧ d r = -f r := by
  apply s.disk_kernel mc mz mono ha ha' flat _ du ddu harmonic decay row₁ row₂
  apply s.cartesian_bound mc mz ha' flat (Z := fun r θ => Z (r * cos θ, r * sin θ)) _ mode
  intro θ
  apply cont.comp ((continuousOn_id.mul continuousOn_const).prodMk
    (continuousOn_id.mul continuousOn_const))
  intro r hr
  change (r * cos θ)^2 + (r * sin θ)^2 ≤ (1 : ℝ)
  calc
    _ = r^2 := by linear_combination r^2 * sin_sq_add_cos_sq θ
    _ ≤ 1 := by nlinarith [hr.1, hr.2.trans ha']

end Dust.Reduction.System
#print axioms Dust.Reduction.System.cartesian_kernel
