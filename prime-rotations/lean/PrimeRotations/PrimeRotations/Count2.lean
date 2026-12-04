import Mathlib
import PrimeRotations.Unique

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Towards counting rotations of prime word length `k`

The general count `#{primitive q : N(q) = p ^ k} = 8 (p + 1) p ^ (k - 1)` is proved in
`PrimeRotations/Count3.lean`.  This file has the combinatorial heart of the recursion
`p ^ k → p ^ (k + 1)`:
among the quaternions `π` of norm `p`, those for which `π * r` stops being primitive
("backtracking") form exactly one orbit `{ε * π₀ : ε a unit}` (`backtrack_orbit`),
plus one more kernel-checked instance of the count.
-/

open Quaternion

namespace PrimeRotations

/-- Backtracking criterion: `π * r ≡ 0 (mod p)` iff `conj π` is a left factor of `r`. -/
theorem red_mul_eq_zero_iff (p : ℕ) (hp0 : p ≠ 0) (π r : ℍ[ℤ]) (hπ : normSq π = (p : ℤ)) :
    red p (π * r) = 0 ↔ ∃ s : ℍ[ℤ], r = star π * s := by
  constructor
  · intro h
    exact exists_eq_mul_of_red p hp0 (star π) r (by rw [Quaternion.normSq_star, hπ])
      (by rw [star_star]; exact h)
  · rintro ⟨s, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := mul_star_mul_eq π s
    rw [red_eq_zero_iff, h0, h1, h2, h3, hπ]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩

/-- **Backtracking is a single unit orbit.** Let `p` be an odd prime, `p ∣ N(r)` and
`r ≢ 0 (mod p)`.  Then there is `π₀` of norm `p` such that, for `π` of norm `p`,
`π * r ≡ 0 (mod p)` iff `π = ε * π₀` for a unit `ε`.  So exactly one left-unit orbit (8 of the
norm-`p` quaternions) fails to extend a primitive `r` to a primitive `π * r`. -/
theorem backtrack_orbit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (r : ℍ[ℤ])
    (hN : (p : ℤ) ∣ normSq r)
    (hr : ¬ ((p : ℤ) ∣ r.re ∧ (p : ℤ) ∣ r.imI ∧ (p : ℤ) ∣ r.imJ ∧ (p : ℤ) ∣ r.imK)) :
    ∃ π₀ : ℍ[ℤ], normSq π₀ = (p : ℤ) ∧ ∀ π : ℍ[ℤ], normSq π = (p : ℤ) →
      (red p (π * r) = 0 ↔ ∃ ε : ℍ[ℤ], normSq ε = 1 ∧ π = ε * π₀) := by
  obtain ⟨ρ, s, hρ, hs⟩ := exists_prime_left_factor p hp r hN hr
  have hρ' : normSq (star ρ) = (p : ℤ) := by rw [Quaternion.normSq_star, hρ]
  have h0 : red p (star ρ * r) = 0 :=
    (red_mul_eq_zero_iff p hp.ne_zero (star ρ) r hρ').mpr ⟨s, by rw [star_star]; exact hs⟩
  refine ⟨star ρ, hρ', fun π hπ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨s', hs'⟩ := (red_mul_eq_zero_iff p hp.ne_zero π r hπ).mp h
    obtain ⟨ε, hε, he⟩ := left_prime_factor_unique p hp hp2 r ρ (star π) s s' hρ
      (by rw [Quaternion.normSq_star, hπ]) hs hs' hr
    refine ⟨star ε, by rw [Quaternion.normSq_star, hε], ?_⟩
    rw [← star_mul, ← he, star_star]
  · rintro ⟨ε, -, rfl⟩
    rw [mul_assoc, red_mul, h0, mul_zero]

/-- One more kernel-checked instance of the count `8 (p + 1) p ^ (k - 1)`: `p = 7`, `k = 2`. -/
theorem card_primQuats_seven_sq : (primQuatsOfNorm 7 (7 ^ 2)).card = 8 * ((7 + 1) * 7) := by
  decide +kernel

end PrimeRotations
