import Seed

open scoped NumberTheorySymbols

namespace Linnik

/-- Every positive Y-smooth number has character one below the least nonresidue. -/
theorem smoothJacobi {p v n Y : ℕ} (hp : p.Prime) (lv : Offset.Least p v)
    (lt : Y < v) (pos : 0 < n) (sm : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ Y) :
    J((n:ℤ) | p) = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      simp
    obtain ⟨q, hq, dvd⟩ := Nat.exists_prime_and_dvd h1
    have small := lt_of_le_of_lt (sm q hq dvd) lt
    have one := Offset.below hp lv hq.pos small
    obtain ⟨m, rfl⟩ := dvd
    have mp : 0 < m := Nat.pos_of_mul_pos_left pos
    have less : m < q * m := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt mp
    have rest := ih m less mp (fun r hr d => sm r hr (dvd_mul_of_dvd_right d q))
    rw [Nat.cast_mul, jacobiSym.mul_left, one, rest, one_mul]

#print axioms smoothJacobi
end Linnik
