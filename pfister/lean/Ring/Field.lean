import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Stationary Cartesian components. Time is index zero. -/
noncomputable section
open scoped ContDiff
namespace Dust
abbrev Space := Fin 3 → ℝ
abbrev Index := Fin 4
abbrev Vec := Index → ℝ
abbrev Tensor := Matrix Index Index ℝ
abbrev Metric := Space → Tensor
def basis (i : Index) : Vec := Pi.single i 1
def spacePart (v : Vec) : Space := fun i => v i.succ
def pairing (g : Tensor) (v w : Vec) : ℝ :=
  ∑ i, ∑ j, g i j * v i * w j
def lower (g : Tensor) (v : Vec) (i : Index) : ℝ := ∑ j, g i j * v j
def partialD (i : Index) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (spacePart (basis i))

structure Fields where
  g : Metric
  gi : Metric
  rho : Space → ℝ
  u : Space → Vec

namespace Fields
variable (F : Fields)
def Γ (a b c : Index) (x : Space) : ℝ :=
  (∑ l, F.gi x a l * (partialD b (fun y => F.g y l c) x +
    partialD c (fun y => F.g y l b) x - partialD l (fun y => F.g y b c) x)) / 2

def ric (b c : Index) (x : Space) : ℝ :=
  ∑ a, (partialD a (F.Γ a b c) x - partialD c (F.Γ a b a) x +
    ∑ l, (F.Γ a a l x * F.Γ l b c x - F.Γ a c l x * F.Γ l b a x))

def acceleration (a : Index) (x : Space) : ℝ :=
  ∑ b, F.u x b * (partialD b (fun y => F.u y a) x +
    ∑ c, F.Γ a b c x * F.u x c)

def continuity (x : Space) : ℝ :=
  ∑ a, (partialD a (fun y => F.rho y * F.u y a) x +
    ∑ b, F.Γ a a b x * F.rho x * F.u x b)

def support : Set Space := closure {x | 0 < F.rho x}

structure Equations : Prop where
  smoothMetric : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j)
  smoothInverse : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j)
  smoothDensity : ContDiff ℝ ∞ F.rho
  smoothVelocity : ∀ i, ContDiff ℝ ∞ (fun x => F.u x i)
  symmetric : ∀ x i j, F.g x i j = F.g x j i
  inverse : ∀ x, F.g x * F.gi x = 1
  timelike : ∀ x, F.g x 0 0 < 0
  spacelike : ∀ x (v : Vec), v 0 = 0 → v ≠ 0 → 0 < pairing (F.g x) v v
  positive : ∀ x, 0 ≤ F.rho x
  future : ∀ x ∈ F.support, 0 < F.u x 0
  unit : ∀ x ∈ F.support, pairing (F.g x) (F.u x) (F.u x) = -1
  freeFall : ∀ x ∈ F.support, ∀ a, F.acceleration a x = 0
  conserved : ∀ x, F.continuity x = 0
  einstein : ∀ x i j, F.ric i j x = 8 * Real.pi * F.rho x *
    (lower (F.g x) (F.u x) i * lower (F.g x) (F.u x) j + F.g x i j / 2)

theorem Equations.weighted_freeFall (h : F.Equations) (x : Space) (a : Index) :
    F.rho x * F.acceleration a x = 0 := by
  rcases (h.positive x).eq_or_lt with e | p
  · rw [← e, zero_mul]
  · rw [h.freeFall x (subset_closure (show x ∈ {y | 0 < F.rho y} from p)) a, mul_zero]
end Fields
end Dust
