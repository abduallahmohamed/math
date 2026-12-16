/-
Erdős–Straus identity families F1–F7 (cf. Salez 2014, Prop. 3), machine-checked.

`Sol n` : 4/n is a sum of three unit fractions with positive integer denominators.
Two solution shapes, then seven families, each stated with exactly the hypotheses used by the
computations (families.py): whenever the divisibility conditions hold for n, `Sol n` holds.
-/
import Mathlib

namespace ErdosStraus

/-- 4/n = 1/x + 1/y + 1/z with positive integers x, y, z. -/
def Sol (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- Shape I: 4ABCD = A + B + nC gives 4/n = 1/(nBCD) + 1/(nACD) + 1/(ABD). -/
theorem sol_of_shapeI {n A B C D : ℕ} (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (h : 4 * A * B * C * D = A + B + n * C) : Sol n := by
  refine ⟨n * B * C * D, n * A * C * D, A * B * D, by positivity, by positivity, by positivity, ?_⟩
  have h' : (4 : ℚ) * A * B * C * D = A + B + n * C := by exact_mod_cast h
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hA' : (A : ℚ) ≠ 0 := by positivity
  have hB' : (B : ℚ) ≠ 0 := by positivity
  have hC' : (C : ℚ) ≠ 0 := by positivity
  have hD' : (D : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination h'

/-- Shape II: 4ABCD = n(A + B) + C gives 4/n = 1/(BCD) + 1/(ACD) + 1/(nABD). -/
theorem sol_of_shapeII {n A B C D : ℕ} (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (h : 4 * A * B * C * D = n * (A + B) + C) : Sol n := by
  refine ⟨B * C * D, A * C * D, n * A * B * D, by positivity, by positivity, by positivity, ?_⟩
  have h' : (4 : ℚ) * A * B * C * D = n * (A + B) + C := by exact_mod_cast h
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hA' : (A : ℚ) ≠ 0 := by positivity
  have hB' : (B : ℚ) ≠ 0 := by positivity
  have hC' : (C : ℚ) ≠ 0 := by positivity
  have hD' : (D : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination h'

/-- F1 (A,B,E): E ∣ A+B and 4AB ∣ n+E. -/
theorem F1 {n A B E : ℕ} (hn : 0 < n) (hA : 0 < A) (hB : 0 < B)
    (h1 : E ∣ A + B) (h2 : 4 * A * B ∣ n + E) : Sol n := by
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := h2
  have hC0 : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · subst h; omega
    · exact h
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; omega
    · exact h
  refine sol_of_shapeI hn hA hB hC0 hD0 ?_
  calc 4 * A * B * C * D = C * (4 * A * B * D) := by ring
    _ = C * (n + E) := by rw [hD]
    _ = E * C + n * C := by ring
    _ = A + B + n * C := by rw [← hC]

/-- F2 (A,B,k): k ∣ A+B and 4AB ∣ nk+1. -/
theorem F2 {n A B k : ℕ} (hn : 0 < n) (hA : 0 < A) (hB : 0 < B)
    (h1 : k ∣ A + B) (h2 : 4 * A * B ∣ n * k + 1) : Sol n := by
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := h2
  have hC0 : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · subst h; omega
    · exact h
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; omega
    · exact h
  refine sol_of_shapeII hn hA hB hC0 hD0 ?_
  calc 4 * A * B * C * D = C * (4 * A * B * D) := by ring
    _ = C * (n * k + 1) := by rw [hD]
    _ = n * (k * C) + C := by ring
    _ = n * (A + B) + C := by rw [← hC]

/-- F3 (B,C,D): 4BCD − 1 ∣ B + nC. -/
theorem F3 {n B C D : ℕ} (hn : 0 < n) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (h : 4 * B * C * D - 1 ∣ B + n * C) : Sol n := by
  obtain ⟨A, hA⟩ := h
  have hpos : 0 < 4 * B * C * D := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 * B * C * D := ⟨4 * B * C * D - 1, by omega⟩
  have hm' : 4 * B * C * D - 1 = m := by omega
  rw [hm'] at hA
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp at hA; omega
    · exact h
  refine sol_of_shapeI hn hA0 hB hC hD ?_
  calc 4 * A * B * C * D = (4 * B * C * D) * A := by ring
    _ = (m + 1) * A := by rw [hm]
    _ = A + m * A := by ring
    _ = A + (B + n * C) := by rw [← hA]
    _ = A + B + n * C := by ring

/-- F4 (B,D,E): 4BDE ∣ n + 4B²D + E. -/
theorem F4 {n B D E : ℕ} (hn : 0 < n) (hB : 0 < B) (hD : 0 < D) (hE : 0 < E)
    (h : 4 * B * D * E ∣ n + 4 * B ^ 2 * D + E) : Sol n := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · subst h; omega
    · exact h
  -- E*C > B, so A := E*C - B is a positive integer
  have hlt : B < E * C := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : 4 * B * D * (E * C) ≤ 4 * B * D * B := Nat.mul_le_mul_left _ hle
    have h2 : 4 * B * D * E * C = 4 * B * D * (E * C) := by ring
    have h3 : 4 * B * D * B = 4 * B ^ 2 * D := by ring
    omega
  obtain ⟨A, hA⟩ : ∃ A, E * C = A + B := ⟨E * C - B, by omega⟩
  have hA0 : 0 < A := by omega
  refine sol_of_shapeI hn hA0 hB hC0 hD ?_
  have hCz : (n : ℤ) + 4 * B ^ 2 * D + E = 4 * B * D * E * C := by exact_mod_cast hC
  have hAz : (E : ℤ) * C = A + B := by exact_mod_cast hA
  have goal : (4 : ℤ) * A * B * C * D = A + B + n * C := by
    have hA' : (A : ℤ) = E * C - B := by linarith
    rw [hA']
    linear_combination (-(C : ℤ)) * hCz
  exact_mod_cast goal

/-- F5 (B,C,F): 4BC ∣ n + F and F ∣ nB + C. -/
theorem F5 {n B C F : ℕ} (hn : 0 < n) (hB : 0 < B) (hC : 0 < C)
    (h1 : 4 * B * C ∣ n + F) (h2 : F ∣ n * B + C) : Sol n := by
  obtain ⟨D, hD⟩ := h1
  obtain ⟨A, hA⟩ := h2
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; omega
    · exact h
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      have : 0 < n * B := by positivity
      omega
    · exact h
  refine sol_of_shapeII hn hA0 hB hC hD0 ?_
  calc 4 * A * B * C * D = A * (4 * B * C * D) := by ring
    _ = A * (n + F) := by rw [hD]
    _ = n * A + F * A := by ring
    _ = n * A + (n * B + C) := by rw [← hA]
    _ = n * (A + B) + C := by ring

/-- F6 (B,D,F): F ∣ 4B²D + 1 and 4BD ∣ n + F. -/
theorem F6 {n B D F : ℕ} (hn : 0 < n) (hB : 0 < B) (_hD : 0 < D)
    (h1 : F ∣ 4 * B ^ 2 * D + 1) (h2 : 4 * B * D ∣ n + F) : Sol n := by
  obtain ⟨C, hC⟩ := h2
  have hC0 : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · subst h; omega
    · exact h
  have hcop : Nat.Coprime F (4 * B * D) := by
    have h3 : F ∣ B * (4 * B * D) + 1 := by
      have : B * (4 * B * D) + 1 = 4 * B ^ 2 * D + 1 := by ring
      rw [this]; exact h1
    have hg1 : Nat.gcd F (4 * B * D) ∣ B * (4 * B * D) + 1 := (Nat.gcd_dvd_left _ _).trans h3
    have hg2 : Nat.gcd F (4 * B * D) ∣ B * (4 * B * D) := Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) B
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hg2).mp hg1)
  have hdiv : F ∣ 4 * B * D * (n * B + C) := by
    have : 4 * B * D * (n * B + C) = n * (4 * B ^ 2 * D + 1) + F := by
      have : 4 * B * D * (n * B + C) = n * (4 * B ^ 2 * D) + 4 * B * D * C := by ring
      rw [this, ← hC]; ring
    rw [this]
    exact Dvd.dvd.add (Dvd.dvd.mul_left h1 n) (dvd_refl F)
  have h4 : F ∣ n * B + C := hcop.dvd_of_dvd_mul_left hdiv
  have h5 : 4 * B * C ∣ n + F := ⟨D, by rw [hC]; ring⟩
  exact F5 hn hB hC0 h5 h4

/-- F7 (C,D,F): gcd(F, 4CD) = 1, 4CD ∣ n + F and F ∣ n² + 4C²D. -/
theorem F7 {n C D F : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hcop : Nat.Coprime F (4 * C * D))
    (h1 : 4 * C * D ∣ n + F) (h2 : F ∣ n ^ 2 + 4 * C ^ 2 * D) : Sol n := by
  obtain ⟨B, hB⟩ := h1
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; omega
    · exact h
  have hdiv : F ∣ 4 * C * D * (n * B + C) := by
    have : 4 * C * D * (n * B + C) = (n ^ 2 + 4 * C ^ 2 * D) + n * F := by
      have : 4 * C * D * (n * B + C) = n * (4 * C * D * B) + 4 * C ^ 2 * D := by ring
      rw [this, ← hB]; ring
    rw [this]
    exact Dvd.dvd.add h2 (Dvd.intro_left n rfl)
  have h4 : F ∣ n * B + C := hcop.dvd_of_dvd_mul_left hdiv
  have h5 : 4 * B * C ∣ n + F := ⟨D, by rw [hB]; ring⟩
  exact F5 hn hB0 hC h5 h4

end ErdosStraus

-- Axiom audit: only the standard axioms of Lean/Mathlib may appear.
#print axioms ErdosStraus.F1
#print axioms ErdosStraus.F2
#print axioms ErdosStraus.F3
#print axioms ErdosStraus.F4
#print axioms ErdosStraus.F5
#print axioms ErdosStraus.F6
#print axioms ErdosStraus.F7
