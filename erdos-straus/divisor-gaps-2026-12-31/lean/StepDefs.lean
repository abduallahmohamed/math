import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Stepanov
open Polynomial
variable {p A B : ℕ} [Fact p.Prime]

noncomputable def col (f : (ZMod p)[X]) (k : Bool) (i : ℕ) : ℕ → (ZMod p)[X]
| 0 => X^i
| r+1 => f * derivative (col f k i r) +
    C ((if k then (((p-1)/2:ℕ) : ZMod p) else 0) - (r:ZMod p)) * derivative f * col f k i r

noncomputable def coeffSum (f : (ZMod p)[X]) (a : Bool × Fin A × Fin B → ZMod p) (r : ℕ) :=
  ∑ t : Bool × Fin A × Fin B, C (a t) * X ^ t.2.2.val * col f t.1 t.2.1.val r

noncomputable def aux (f : (ZMod p)[X]) (a : Bool × Fin A × Fin B → ZMod p) :=
  ∑ t : Bool × Fin A × Fin B, C (a t) * X ^ (p*t.2.2.val) *
    (if t.1 then f ^ ((p-1)/2) else 1) * X ^ t.2.1.val
end Stepanov
