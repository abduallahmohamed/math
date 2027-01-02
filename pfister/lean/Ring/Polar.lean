import Ring.Center
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Ring.Reduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Polar reduction of an individual mode of the cylinder linearization.
The angular acceleration differentiates Cartesian components, so both
rotating-frame terms must be kept. Equations are multiplied through by r².
Here m = r² p and q = 2Real.piw. -/
noncomputable section
namespace Dust.Polar
open Real Set Filter Topology

def C (n a t : ℝ) := a * cos (n * t)
def S (n a t : ℝ) := a * sin (n * t)

lemma dC (n a t : ℝ) : HasDerivAt (C n a) (-n * S n a t) t := by
  have ht : HasDerivAt (fun x => n * x) n t := by
    simpa using (hasDerivAt_id' t).const_mul n
  convert ht.cos.const_mul a using 1
  · rfl
  unfold S
  ring

lemma dS (n a t : ℝ) : HasDerivAt (S n a) (n * C n a t) t := by
  have ht : HasDerivAt (fun x => n * x) n t := by
    simpa using (hasDerivAt_id' t).const_mul n
  convert ht.sin.const_mul a using 1
  · rfl
  unfold C
  ring

lemma ddC (n a t : ℝ) : deriv (deriv (C n a)) t = -n^2 * C n a t := by
  rw [show deriv (C n a) = fun z => -n * S n a z from funext (fun z => (dC n a z).deriv)]
  rw [((dS n a t).const_mul (-n)).deriv]
  ring

def X (n f d t : ℝ) := cos t * C n f t - sin t * S n d t
def Y (n f d t : ℝ) := sin t * C n f t + cos t * S n d t

lemma X_start (n f d t : ℝ) :
    HasDerivAt (X n f d) ((-sin t * C n f t + cos t * (-n * S n f t)) -
      (cos t * S n d t + sin t * (n * C n d t))) t :=
  ((hasDerivAt_cos t).fun_mul (dC n f t)).fun_sub
    ((hasDerivAt_sin t).fun_mul (dS n d t))

lemma Y_start (n f d t : ℝ) :
    HasDerivAt (Y n f d) ((cos t * C n f t + sin t * (-n * S n f t)) +
      (-sin t * S n d t + cos t * (n * C n d t))) t :=
  ((hasDerivAt_sin t).fun_mul (dC n f t)).fun_add
    ((hasDerivAt_cos t).fun_mul (dS n d t))

lemma dX (n f d : ℝ) :
    deriv (X n f d) = fun t => -Y n (f+n*d) (n*f+d) t := by
  ext t
  rw [(X_start n f d t).deriv]
  unfold Y S C
  ring

lemma dY (n f d : ℝ) :
    deriv (Y n f d) = X n (f+n*d) (n*f+d) := by
  ext t
  rw [(Y_start n f d t).deriv]
  unfold X S C
  ring

lemma ddX (n f d t : ℝ) :
    deriv (deriv (X n f d)) t =
      -X n (f+n*d+n*(n*f+d)) (n*(f+n*d)+(n*f+d)) t := by
  rw [dX, deriv.fun_neg, dY]

lemma ddY (n f d t : ℝ) :
    deriv (deriv (Y n f d)) t =
      -Y n (f+n*d+n*(n*f+d)) (n*(f+n*d)+(n*f+d)) t := by
  rw [dY, dX]

/-- The polar components of pD²Z + Hess(U)Z + ∇δU = 0, multiplied by r². -/
def Accel (n m q f d : ℝ) (u : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ t : ℝ,
    m * (cos t * deriv (deriv (X n f d)) t + sin t * deriv (deriv (Y n f d)) t) +
      (r^2 * q - m) * C n f t + r^2 * deriv (fun x => C n (u x) t) r = 0 ∧
    m * (-sin t * deriv (deriv (X n f d)) t + cos t * deriv (deriv (Y n f d)) t) +
      m * S n d t + r * deriv (C n (u r)) t = 0

variable {n : ℕ} {m q u f d : ℝ → ℝ} {r : ℝ}

variable {M Q F D : ℝ}

theorem row₁ (ha : Accel n M Q F D u r) :
    (r^2 * Q - (2 + (n : ℝ)^2) * M) * F -
      2 * n * M * D + r^2 * deriv u r = 0 := by
  have h := (ha 0).1
  simp [ddX, X, C] at h
  linear_combination h

theorem row₂ (hn : 1 ≤ n) (ha : Accel n M Q F D u r) :
    -2 * n * M * F - (n : ℝ)^2 * M * D - n * r * u r = 0 := by
  let t := Real.pi / 2 / n
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have st : (n : ℝ) * t = Real.pi / 2 := mul_div_cancel₀ _ hp.ne'
  have h := (ha t).2
  rw [ddX, ddY, (dC _ _ _).deriv] at h
  simp [X, Y, C, S, st] at h
  linear_combination h + (M * (n * (F + n * D) + (n * F + D))) * sin_sq_add_cos_sq t

/-- The scaled polar Laplacian of U and divergence of the matter perturbation.
Use the expanded radial divergence q Zr + r ∂r(q Zr). -/
def Poisson (n : ℝ) (q u f d : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ t : ℝ,
    r^2 * deriv (deriv (fun x => C n (u x) t)) r +
      r * deriv (fun x => C n (u x) t) r +
      deriv (deriv (C n (u r))) t =
    -r * (q r * C n (f r) t +
      r * deriv (fun x => q x * C n (f x) t) r + q r * deriv (S n (d r)) t)

theorem poisson_raw (hp : Poisson n q u f d r) :
    r^2 * deriv (deriv u) r + r * deriv u r - (n : ℝ)^2 * u r =
      -r * (q r * f r + r * deriv (fun x => q x * f x) r + q r * (n * d r)) := by
  have h := hp 0
  rw [ddC, (dS _ _ _).deriv] at h
  simp [C] at h
  linear_combination h

theorem poisson {g h : ℝ → ℝ} (hn : 1 ≤ n) (hm : 0 < m r)
    (hr : f r = r * g r) (hu : u r = m r * h r)
    (ha : Accel n (m r) (q r) (f r) (d r) u r) (hp : Poisson n q u f d r) :
    r^2 * deriv (deriv u) r + r * deriv u r - (n : ℝ)^2 * u r =
      r^2 * (-deriv (fun x => q x * f x) r + q r * (g r + h r)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ) * d r = r * (-2 * g r - h r) := by
    apply mul_left_cancel₀ (mul_pos hn' hm).ne'
    have eq := row₂ hn ha
    rw [hr, hu] at eq
    linear_combination -eq
  rw [poisson_raw hp, he, hr]
  ring

theorem vacuum_poisson (hp : Poisson n (fun _ => 0) u f d r) :
    r^2 * deriv (deriv u) r + r * deriv u r - (n : ℝ)^2 * u r = 0 := by
  simpa using poisson_raw hp

/-- Transfer the polar PDE for a single mode to the disk system. No ODE,
boundary matching or coefficient formulas are assumed. -/
theorem reduction (hn : 1 ≤ n)
    (mass : ∀ r ∈ Ioc 0 1, 0 < m r)
    (mc : ContinuousOn m (Icc 0 1))
    (dm : ∀ r ∈ Ioo 0 1, HasDerivAt m (r * q r) r)
    (edge : q 1 = 0)
    (fc : ContinuousOn f (Ioc 0 1)) (uc : ContinuousOn u (Ioc 0 1))
    (fd : DifferentiableOn ℝ f (Ioo 0 1)) (ud : DifferentiableOn ℝ u (Ioo 0 1))
    (twice : ∀ r ∈ Ioo 0 1, DifferentiableAt ℝ (deriv u) r)
    (flux : ∀ r ∈ Ioo 0 1, DifferentiableAt ℝ (fun x => q x * f x) r)
    (ha : ∀ r ∈ Ioc 0 1, Accel n (m r) (q r) (f r) (d r) u r)
    (hp : ∀ r ∈ Ioo 0 1, Poisson n q u f d r) :
    Reduction.System n m q u f d (fun r => f r / r) (fun r => u r / m r)
      (fun r => r^2 * q r / m r) := by
  have md : DifferentiableOn ℝ m (Ioo 0 1) :=
    fun r hr => (dm r hr).differentiableAt.differentiableWithinAt
  have fr : ∀ r ∈ Ioc 0 1, f r = r * (f r / r) :=
    fun r hr => (mul_div_cancel₀ (f r) hr.1.ne').symm
  have ur : ∀ r ∈ Ioc 0 1, u r = m r * (u r / m r) :=
    fun r hr => (mul_div_cancel₀ (u r) (mass r hr).ne').symm
  refine ⟨hn, mass, dm, fun r hr => div_mul_cancel₀ _ (mass r hr).ne', edge,
    fc.div continuousOn_id (fun _ hr => hr.1.ne'),
    uc.div (mc.mono Ioc_subset_Icc_self) (fun x hx => (mass x hx).ne'),
    fd.div differentiableOn_id (fun _ hr => hr.1.ne'),
    ud.div md (fun x hx => (mass x (Ioo_subset_Ioc_self hx)).ne'), fr, ur,
    twice, flux, fun r hr => row₁ (n := n) (ha r hr), fun r hr => row₂ hn (ha r hr), ?_⟩
  intro r hr
  have hi := Ioo_subset_Ioc_self hr
  exact poisson (g := fun x => f x / x) (h := fun x => u x / m x) hn (mass r hi) (fr r hi) (ur r hi) (ha r hi) (hp r hr)

/-- Exclusion on the full disk from the interior and exterior polar PDEs. -/
theorem polar_kernel (hn : 1 ≤ n)
    (mass : ∀ r ∈ Ioc 0 1, 0 < m r)
    (mc : ContinuousOn m (Icc 0 1))
    (dm : ∀ r ∈ Ioo 0 1, HasDerivAt m (r * q r) r)
    (edge : q 1 = 0)
    (fc : ContinuousOn f (Ioc 0 1)) (uc : ContinuousOn u (Ioc 0 1))
    (fd : DifferentiableOn ℝ f (Ioo 0 1)) (ud : DifferentiableOn ℝ u (Ioo 0 1))
    (twice : ∀ r ∈ Ioo 0 1, DifferentiableAt ℝ (deriv u) r)
    (flux : ∀ r ∈ Ioo 0 1, DifferentiableAt ℝ (fun x => q x * f x) r)
    (ha : ∀ r ∈ Ioc 0 1, Accel n (m r) (q r) (f r) (d r) u r)
    (hp : ∀ r ∈ Ioo 0 1, Poisson n q u f d r)
    (mz : m 0 = 0) (mono : AntitoneOn q (Icc 0 1)) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (flat : ∀ x ∈ Ioo 0 a, q x = q 0)
    {Z : ℝ × ℝ → ℝ × ℝ}
    (cont : ContinuousOn Z {p | p.1^2 + p.2^2 ≤ 1})
    (mode : ∀ r ∈ Ioc 0 a, ∀ θ : ℝ,
      Z (r * cos θ, r * sin θ) =
        (cos θ * (f r * cos (n * θ)) - sin θ * (d r * sin (n * θ)),
         sin θ * (f r * cos (n * θ)) + cos θ * (d r * sin (n * θ))))
    (du : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ u x)
    (ddu : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ (deriv u) x)
    (harmonic : ∀ x ∈ Ioi (1 : ℝ), Poisson n (fun _ => 0) u f d x)
    (decay : Tendsto u atTop (𝓝 0))
    (vac : ∀ x ∈ Ioo (1 : ℝ) 2, Accel n (m 1) 0 (f x) (d x) u x) :
    ∀ r ∈ Ioo (0 : ℝ) 2, f r = (if n = 1 then f 1 else 0) ∧ d r = -f r := by
  have s := reduction hn mass mc dm edge fc uc fd ud twice flux ha hp
  exact s.cartesian_kernel mc mz mono ha₀ ha₁ flat cont mode du ddu
    (fun x hx => vacuum_poisson (n := n) (harmonic x hx)) decay
    (fun x hx => by simpa only [mul_zero] using row₁ (n := n) (vac x hx)) (fun x hx => row₂ hn (vac x hx))

end Dust.Polar
#print axioms Dust.Polar.polar_kernel

namespace Dust.Polar
open Set

/-- The axisymmetric displacement in the reflection subspace has no tangential
component. The Poisson equation integrates to u' = -qf on the regular disk. -/
theorem radial_zero {m q u f : ℝ → ℝ} {R : ℝ}
    (mass : ∀ r ∈ Ioo 0 R, 0 < m r)
    (cp : ContinuousOn (deriv u) (Ico 0 R))
    (cf : ContinuousOn (fun x => q x * f x) (Ico 0 R))
    (twice : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv u) r)
    (flux : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (fun x => q x * f x) r)
    (ha : ∀ r ∈ Ioo 0 R, Accel 0 (m r) (q r) (f r) 0 u r)
    (hp : ∀ r ∈ Ioo 0 R, Poisson 0 q u f (fun _ => 0) r) :
    ∀ r ∈ Ioo 0 R, f r = 0 ∧ deriv u r = 0 := by
  intro r hr
  let J := fun x : ℝ => x * (deriv u x + q x * f x)
  have hcont : ContinuousOn J (Icc 0 r) :=
    (continuousOn_id.mul (cp.add cf)).mono (fun x hx => ⟨hx.1, hx.2.trans_lt hr.2⟩)
  have hder : ∀ x ∈ Ioo 0 r, HasDerivAt J 0 x := by
    intro x hx
    have hi : x ∈ Ioo 0 R := ⟨hx.1, hx.2.trans hr.2⟩
    have eq := poisson_raw (n := 0) (by simpa using hp x hi :
      Poisson ((0 : ℕ) : ℝ) q u f (fun _ => 0) x)
    norm_num at eq
    have de := (hasDerivAt_id' x).fun_mul
      ((twice x hi).hasDerivAt.fun_add (flux x hi).hasDerivAt)
    convert de using 1
    apply mul_left_cancel₀ hx.1.ne'
    linear_combination -eq
  obtain ⟨x, _, he⟩ := exists_hasDerivAt_eq_slope J (fun _ => 0) hr.1 hcont hder
  have eq : deriv u r + q r * f r = 0 := by
    simpa [J, hr.1.ne', eq_comm] using he
  have a := row₁ (n := 0) (by simpa using ha r hr :
    Accel ((0 : ℕ) : ℝ) (m r) (q r) (f r) 0 u r)
  norm_num at a
  have z : f r = 0 := by
    apply mul_left_cancel₀ (mass r hr).ne'
    linear_combination (r^2 * eq - a) / 2
  exact ⟨z, by simpa [z] using eq⟩
end Dust.Polar
#print axioms Dust.Polar.radial_zero
