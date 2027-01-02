import Ring.Field
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation

/-! The target proposition. The spatial chart is global Cartesian, with a smooth
axial action including its fixed axis. The ADM mass is specified through the
leading 1/r coefficient and its differentiated expansion. -/
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust
abbrev Disk := Fin 2 → ℝ
def radiusSq (a : Disk) := a 0 ^ 2 + a 1 ^ 2
def rotation (θ : ℝ) (a : Disk) : Disk :=
  ![Real.cos θ * a 0 - Real.sin θ * a 1, Real.sin θ * a 0 + Real.cos θ * a 1]
def xy (x : Space) : Disk := ![x 0, x 1]
def spin (θ : ℝ) (x : Space) : Space :=
  ![rotation θ (xy x) 0, rotation θ (xy x) 1, x 2]
def liftSpin (θ : ℝ) (v : Vec) : Vec := Fin.cons (v 0) (spin θ (spacePart v))
def axial (x : Space) : Vec := ![0, -x 1, x 0, 0]
def radial (x : Space) := Real.sqrt (radiusSq (xy x) + x 2 ^ 2)
def flat (i j : Index) : ℝ := if i = j then (if i = 0 then -1 else 1) else 0
def cylinder (p : Disk) (θ : ℝ) : Space :=
  ![p 0 * Real.cos θ, p 0 * Real.sin θ, p 1]

structure Tube where
  X : Disk → Disk
  rate : ℝ → ℝ
  smooth : ContDiff ℝ ∞ X
  injective : Set.InjOn X {a | radiusSq a ≤ 1}
  regular : ∀ a, radiusSq a ≤ 1 → Function.Injective (fderiv ℝ X a)
  offAxis : ∀ a, radiusSq a ≤ 1 → 0 < X a 0
  forward : ∀ a, radiusSq a ≤ 1 → 0 < rate (radiusSq a)

def Tube.point (T : Tube) (a : Disk) := cylinder (T.X a)
def Tube.turn (T : Tube) (a : Disk) : Disk :=
  T.rate (radiusSq a) • (![-a 1, a 0] : Disk)

def Fields.Isolated (F : Fields) : Prop :=
  ∃ A : Tensor, 0 < (∑ i : Fin 3, A i.succ i.succ) / 6 ∧
    ∀ i j, Tendsto (fun x => radial x * (F.g x i j - flat i j)) (comap radial atTop)
      (𝓝 (A i j)) ∧ ∀ k : Fin 3, Tendsto (fun x =>
        radial x ^ 2 * partialD k.succ (fun y => F.g y i j) x +
          A i j * (x k / radial x)) (comap radial atTop) (𝓝 0)

structure Star (F : Fields) (T : Tube) : Prop extends F.Equations where
  isolated : F.Isolated
  symmetry : ∀ θ x v w, pairing (F.g (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
    pairing (F.g x) v w
  densitySymm : ∀ θ x, F.rho (spin θ x) = F.rho x
  flowSymm : ∀ θ, ∀ x ∈ F.support, F.u (spin θ x) = liftSpin θ (F.u x)
  interior : ∀ x, 0 < F.rho x ↔ ∃ a θ, radiusSq a < 1 ∧ T.point a θ = x
  closedTube : ∀ x, x ∈ F.support ↔ ∃ a θ, radiusSq a ≤ 1 ∧ T.point a θ = x
  momentum : ∃ L : ℝ, 0 < L ∧ ∀ x ∈ F.support, pairing (F.g x) (F.u x) (axial x) = L
  circulation : ∀ a, radiusSq a ≤ 1 → ∀ θ,
    let x := T.point a θ
    let u := F.u x
    (![Real.cos θ * u 1 + Real.sin θ * u 2, u 3] : Disk) =
      u 0 • (fderiv ℝ T.X a (T.turn a))
  complete : ∀ x ∈ F.support, ∃ γ : ℝ → Vec, spacePart (γ 0) = x ∧
    ∀ s, spacePart (γ s) ∈ F.support ∧ HasDerivAt γ (F.u (spacePart (γ s))) s

def StationaryDustTorus : Prop := ∃ F T, Star F T
end Dust
