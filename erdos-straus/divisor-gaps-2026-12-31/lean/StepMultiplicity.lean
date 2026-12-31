import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Stepanov
open Polynomial

/-- Distinct points of vanishing of the first D ordinary derivatives
(counting the polynomial as derivative zero) consume D degrees each.
The restriction on D makes the integers through D-1 invertible. -/
theorem count {p D : ℕ} [Fact p.Prime] (hp : D < p)
    (F : (ZMod p)[X]) (hF : F ≠ 0) (S : Finset (ZMod p))
    (h : ∀ x ∈ S, ∀ r < D, ((derivative^[r]) F).eval x = 0) :
    S.card * D ≤ F.natDegree := by
  have mult (x : ZMod p) (hx : x ∈ S) : D ≤ F.roots.count x := by
    rw [count_roots]
    cases D with
    | zero => exact Nat.zero_le _
    | succ n =>
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hF
      · exact fun m hm => h x hx m (Nat.lt_succ_of_le hm)
      · intro m hm hpos
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro e
        have dvd := (ZMod.natCast_eq_zero_iff m p).mp e
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) dvd
        omega
  calc
    S.card * D = ∑ _x ∈ S, D := by simp
    _ ≤ ∑ x ∈ S, F.roots.count x := Finset.sum_le_sum mult
    _ ≤ ∑ x : ZMod p, F.roots.count x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    _ = F.roots.card := Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
    _ ≤ F.natDegree := F.card_roots'

#print axioms count
end Stepanov
