import StepConstraints
import StepDerivatives
import StepNonzero
import StepMultiplicity
import StepArithmetic
import StepReal

namespace Stepanov
open Polynomial
open scoped Classical

/-- One-sided elementary character bound for squarefree polynomials of degree ≤ 14.
The count includes inputs which give zero. -/
theorem bound (p : ℕ) [Fact p.Prime] (hp : 1000000 ≤ p)
    (f : (ZMod p)[X]) (hl : 0 < f.natDegree) (hd : f.natDegree ≤ 14)
    (hs : Squarefree f) :
    ((Finset.univ.filter (fun a : ZMod p => IsSquare (f.eval a))).card : ℝ)
      ≤ (p:ℝ) / 2 + 200 * (p : ℝ) ^ ((3:ℝ)/4) := by
  obtain ⟨A,B,D,ha,hD,hc,hA,hd₁,he,hp₄⟩ := parameters hp
  obtain ⟨a,haz,eqs⟩ := constraints f hd hc
  let T := Finset.univ.filter (fun x : ZMod p => IsSquare (f.eval x))
  let S := T.filter (fun x => f.eval x ≠ 0)
  let Z := T.filter (fun x => ¬ f.eval x ≠ 0)
  have split : S.card + Z.card = T.card :=
    Finset.card_filter_add_card_filter_not (s:=T) (fun x => f.eval x ≠ 0)
  have z : Z.card ≤ f.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    apply (mem_roots hs.ne_zero).mpr
    exact not_not.mp (Finset.mem_filter.mp (show x ∈ Z from hx)).2
  have s : S.card * D ≤ p*B+7*p+A := by
    refine (count hD _ (nonzero ha f hl hs a haz) S ?_).trans (degree_aux f hd a)
    intro x hx r hr
    obtain ⟨ht,hne⟩ := Finset.mem_filter.mp hx
    exact vanish f a x hne (Finset.mem_filter.mp ht).2 r (eqs r hr)
  apply real_bound (by omega : 1 ≤ p) hd₁ he hp₄
  change T.card * D ≤ _
  rw [← split, add_mul]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (z.trans hd))

#print axioms bound
end Stepanov
