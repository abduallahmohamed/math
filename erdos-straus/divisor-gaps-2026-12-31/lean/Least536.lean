import Records
import Seed
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum.LegendreSymbol

open scoped NumberTheorySymbols
namespace Records.Input536

/-- Every small r other than 1231 shares a factor with p-1.
Checking gcd avoids deciding primality for the whole interval. -/
def check : ℕ → Bool
  | 0 => true
  | i+1 => (i+2 == 1231 || Nat.gcd (i+2) (p-1) != 1) && check i

theorem shares (i : ℕ) (h : check i = true) (r : ℕ) (hr : 2 ≤ r) (u : r ≤ i+1)
    (e : r ≠ 1231) : ¬ Nat.Coprime r (p-1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    by_cases t : r=i+2
    · subst r
      exact h.1.resolve_left e
    exact ih h.2 (by omega)

set_option maxRecDepth 16384 in
theorem checked : check 1235 = true := by decide +kernel

theorem small_mod : ∀ r ∈ Finset.range 1237, Nat.Prime r → r ≠ 1231 → p%r=1 := by
  intro r hr pr e
  have t := shares 1235 checked r pr.two_le (by rw [Finset.mem_range] at hr; omega) e
  have d : r ∣ p-1 := Classical.byContradiction fun hn => t (pr.coprime_iff_not_dvd.mpr hn)
  have big : 1 ≤ p := by decide
  conv_lhs => rw [← Nat.sub_add_cancel big,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,zero_add,Nat.mod_mod]
  exact Nat.mod_eq_of_lt pr.one_lt

theorem reduce {r a : ℕ} (odd : Odd r) (eq : p%r=a) :
    J((r:ℤ) | p) = J((a:ℤ) | r) := by
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four (show p%4=1 by decide) odd,
    jacobiSym.mod_left, ← Int.natCast_emod, eq]

theorem small_prime {r : ℕ} (hr : r.Prime) (small : r<1237) : J((r:ℤ) | p) = 1 := by
  rcases hr.eq_two_or_odd with eq|odd
  · subst r
    have op : Odd p := Nat.odd_iff.mpr (by decide)
    rw [Nat.cast_ofNat,jacobiSym.at_two op,ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  by_cases exc : r=1231
  · subst r
    rw [reduce (Nat.odd_iff.mpr odd) (show p%1231=802 by decide)]
    norm_num
  rw [reduce (Nat.odd_iff.mpr odd) (small_mod r (Finset.mem_range.mpr small) hr exc),
    Nat.cast_one,jacobiSym.one_left]

theorem small_pos : ∀ x : ℕ, 0<x → x<1237 → J((x:ℤ) | p) = 1 := by
  refine induction_on_primes (by omega) (by simp) ?_
  intro r a hr ih pos lt
  have ap : 0<a := Nat.pos_of_mul_pos_left pos
  have rp := hr.pos
  have rs : r<1237 := lt_of_le_of_lt (Nat.le_mul_of_pos_right r ap) lt
  have as' : a<1237 := lt_of_le_of_lt (Nat.le_mul_of_pos_left a rp) lt
  rw [Nat.cast_mul,jacobiSym.mul_left,small_prime hr rs,ih ap as',one_mul]

theorem least : Offset.Least p 1237 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · rw [reduce (Nat.odd_iff.mpr (by decide : 1237%2=1)) (show p%1237=201 by decide)]
    norm_num
  · intro x xp neg
    by_contra! xs
    rw [small_pos x xp xs] at neg
    omega

#print axioms least
end Records.Input536
