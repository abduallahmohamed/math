import Ring.Modes
import Ring.Exterior
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! q = 2πw, m = r²p, f = rg, u = mh. -/
noncomputable section
namespace Dust.Reduction
open Set Filter Topology

structure System (n : ℕ) (m q u f d g h α : ℝ → ℝ) : Prop where
  freq : 1 ≤ n
  mass : ∀ r ∈ Ioc 0 1, 0 < m r
  dm : ∀ r ∈ Ioo 0 1, HasDerivAt m (r * q r) r
  alpha : ∀ r ∈ Ioc 0 1, α r * m r = r^2 * q r
  edge : q 1 = 0
  gc : ContinuousOn g (Ioc 0 1)
  hc : ContinuousOn h (Ioc 0 1)
  gd : DifferentiableOn ℝ g (Ioo 0 1)
  hd : DifferentiableOn ℝ h (Ioo 0 1)
  radial : ∀ r ∈ Ioc 0 1, f r = r * g r
  potential : ∀ r ∈ Ioc 0 1, u r = m r * h r
  twice : ∀ r ∈ Ioo 0 1, DifferentiableAt ℝ (deriv u) r
  flux : ∀ r ∈ Ioo 0 1, DifferentiableAt ℝ (fun x => q x * f x) r
  row₁ : ∀ r ∈ Ioc 0 1,
    (r^2 * q r - (2 + (n : ℝ)^2) * m r) * f r -
      2 * n * m r * d r + r^2 * deriv u r = 0
  row₂ : ∀ r ∈ Ioc 0 1,
    -2 * n * m r * f r - (n : ℝ)^2 * m r * d r - n * r * u r = 0
  poisson : ∀ r ∈ Ioo 0 1, r^2 * deriv (deriv u) r + r * deriv u r -
    (n : ℝ)^2 * u r = r^2 * (-deriv (fun x => q x * f x) r + q r * (g r + h r))

namespace System
variable {n : ℕ} {m q u f d g h α : ℝ → ℝ}
variable (s : System n m q u f d g h α)
include s

theorem angular (r : ℝ) (hr : r ∈ Ioc 0 1) :
    (n : ℝ) * d r = r * (-2 * g r - h r) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast s.freq
  apply mul_left_cancel₀ (mul_pos hn (s.mass r hr)).ne'
  have eq := s.row₂ r hr
  rw [s.radial r hr, s.potential r hr] at eq
  linear_combination -eq

theorem balance (r : ℝ) (hr : r ∈ Ioc 0 1) :
    r * deriv u r + 2 * u r + r * (q r * f r) =
      ((n : ℝ)^2 - 2) * (m r * g r) := by
  apply mul_left_cancel₀ hr.1.ne'
  have eq := s.row₁ r hr
  rw [s.radial r hr] at eq
  rw [s.radial r hr, s.potential r hr]
  linear_combination eq + 2 * m r * s.angular r hr

theorem edge_match (bc : deriv u 1 + (n : ℝ) * u 1 = 0) :
    ((n : ℝ)^2 - 2) * g 1 + (n - 2 : ℝ) * h 1 = 0 := by
  have hr : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have eq := s.balance 1 hr
  rw [s.edge, s.potential 1 hr] at eq
  rw [s.potential 1 hr] at bc
  apply mul_left_cancel₀ (s.mass 1 hr).ne'
  linear_combination bc - eq

theorem du (r : ℝ) (hr : r ∈ Ioo 0 1) :
    HasDerivAt u (r * q r * h r + m r * deriv h r) r := by
  apply ((s.dm r hr).mul (s.hd.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
  exact s.potential x (Ioo_subset_Ioc_self hx)

theorem dh (r : ℝ) (hr : r ∈ Ioo 0 1) :
    r * deriv h r = ((n : ℝ)^2 - 2 - α r) * g r - (α r + 2) * h r := by
  have hc := Ioo_subset_Ioc_self hr
  have b := s.balance r hc
  rw [s.radial r hc, s.potential r hc, (s.du r hr).deriv] at b
  apply mul_left_cancel₀ (s.mass r hc).ne'
  linear_combination b + (g r + h r) * s.alpha r hc

theorem deriv_balance (r : ℝ) (hr : r ∈ Ioo 0 1) :
    r * deriv (deriv u) r + 3 * deriv u r + q r * f r +
    r * deriv (fun x => q x * f x) r =
    ((n : ℝ)^2 - 2) * (r * q r * g r + m r * deriv g r) := by
  have v := (s.twice r hr).hasDerivAt
  have u' := (s.du r hr).differentiableAt.hasDerivAt
  have i := hasDerivAt_id' r
  have l := ((i.fun_mul v).add (u'.const_mul 2)).add (i.fun_mul (s.flux r hr).hasDerivAt)
  have z := ((s.dm r hr).fun_mul (s.gd.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt).const_mul
    ((n : ℝ)^2 - 2)
  have eq := l.unique (z.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact s.balance x (Ioo_subset_Ioc_self hx)))
  linear_combination eq

theorem dg (r : ℝ) (hr : r ∈ Ioo 0 1) :
    r * deriv g r = (2 - α r) * g r +
      ((α r + (n : ℝ)^2 - 4) / ((n : ℝ)^2 - 2)) * h r := by
  have k : (n : ℝ)^2 - 2 ≠ 0 := by
    have hn := s.freq
    by_cases e : n = 1
    · norm_num [e]
    have h2 : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith
  have hc := Ioo_subset_Ioc_self hr
  have eq := s.deriv_balance r hr
  have b := s.balance r hc
  have p := s.poisson r hr
  rw [s.radial r hc] at eq
  rw [s.radial r hc, s.potential r hc] at b
  rw [s.potential r hc] at p
  field_simp
  apply mul_left_cancel₀ (s.mass r hc).ne'
  linear_combination -r * eq + p + 2 * b + (((n : ℝ)^2 - 2) * g r - h r) * s.alpha r hc

end System
end Dust.Reduction

namespace Dust.Reduction.System
open Set
variable {n : ℕ} {m q u f d g h α : ℝ → ℝ}
variable (s : System n m q u f d g h α)
include s

theorem mass_mean (mc : ContinuousOn m (Icc 0 1)) (mz : m 0 = 0)
    (r : ℝ) (hr : r ∈ Ioc 0 1) :
    ∃ t ∈ Ioo 0 r, 2 * m r - r^2 * q r = 2 * r * t * (q t - q r) := by
  let F := fun x : ℝ => 2 * m x - x^2 * q r
  have cont : ContinuousOn F (Icc 0 r) :=
    ((continuousOn_const.mul mc).sub ((continuousOn_id.pow 2).mul continuousOn_const)).mono
      (Icc_subset_Icc le_rfl hr.2)
  have der : ∀ x ∈ Ioo 0 r, HasDerivAt F (2 * x * (q x - q r)) x := by
    intro x hx
    have hm := s.dm x ⟨hx.1, hx.2.trans_le hr.2⟩
    convert (hm.const_mul 2).sub (((hasDerivAt_id' x).pow 2).mul_const (q r)) using 1
    norm_num; ring
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope F _ hr.1 cont der
  simp [F, mz] at eq
  exact ⟨t, ht, by linear_combination -(eq_div_iff hr.1.ne').mp eq⟩

theorem alpha_bounds (mc : ContinuousOn m (Icc 0 1)) (mz : m 0 = 0)
    (mono : AntitoneOn q (Icc 0 1)) (r : ℝ) (hr : r ∈ Ioo 0 1) :
    α r ∈ Icc (0 : ℝ) 2 := by
  have hc := Ioo_subset_Ioc_self hr
  have hi := Ioo_subset_Icc_self hr
  have mp := s.mass r hc
  obtain ⟨t, ht, eq⟩ := s.mass_mean mc mz r hc
  have hq := mono hi ⟨zero_le_one, le_rfl⟩ hr.2.le
  rw [s.edge] at hq
  have htq := mono ⟨ht.1.le, (ht.2.trans hr.2).le⟩ hi ht.2.le
  constructor
  · apply le_of_mul_le_mul_right _ mp
    rw [zero_mul, s.alpha r hc]
    exact mul_nonneg (sq_nonneg _) hq
  · apply le_of_mul_le_mul_right _ mp
    rw [s.alpha r hc, ← sub_nonneg, eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) hr.1.le) ht.1.le) (sub_nonneg.mpr htq)

theorem core (mc : ContinuousOn m (Icc 0 1)) (mz : m 0 = 0)
    {a : ℝ} (ha : a ≤ 1) (flat : ∀ x ∈ Ioo 0 a, q x = q 0)
    (r : ℝ) (hr : r ∈ Ioo 0 a) : α r = 2 := by
  have hc : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr.2.le.trans ha⟩
  obtain ⟨t, ht, eq⟩ := s.mass_mean mc mz r hc
  rw [flat t ⟨ht.1, ht.2.trans hr.2⟩, flat r hr, sub_self, mul_zero] at eq
  apply mul_left_cancel₀ (s.mass r hc).ne'
  have z := s.alpha r hc
  rw [flat r hr] at z
  linear_combination z - eq

open Filter Topology

/-- Complete positive-frequency displacement conclusion on the matter disk
and the empty outer annulus. Inputs are the second order radial PDEs. -/
theorem disk_kernel (mc : ContinuousOn m (Icc 0 1)) (mz : m 0 = 0)
    (mono : AntitoneOn q (Icc 0 1)) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (flat : ∀ x ∈ Ioo 0 a, q x = q 0)
    (bounded : n ≠ 1 → ∃ M : ℝ, ∀ r ∈ Ioc 0 a, (h r - (n-2 : ℝ) * g r)^2 ≤ M)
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
  have bc := s.edge_match (Exterior.robin s.freq du ddu harmonic decay)
  have inside := Modes.only_translation ha ha' s.freq s.gc s.gd s.hc s.hd bounded
    (s.core mc mz ha' flat) (s.alpha_bounds mc mz mono) s.dg s.dh bc s.radial s.angular
  intro r hr
  rcases le_or_gt r 1 with hle | gt
  · exact inside r ⟨hr.1, hle⟩
  have hi : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  refine Exterior.annulus s.freq du ddu harmonic decay (s.mass 1 hi) ?_ row₁ row₂ r ⟨gt, hr.2⟩
  obtain ⟨ef, ed⟩ := inside 1 hi
  have e := s.angular 1 hi
  rw [s.potential 1 hi, ← ef, s.radial 1 hi]
  rw [ed, s.radial 1 hi] at e
  rw [s.radial 1 hi] at ef
  by_cases hn : n = 1
  · subst n
    norm_num at e ⊢
    linear_combination m 1 * e
  · rw [ite_eq_right hn] at ef
    simp only [one_mul] at ef
    rw [ef] at e ⊢
    simp at e
    simp [e]

end Dust.Reduction.System
#print axioms Dust.Reduction.System.disk_kernel
