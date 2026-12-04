import Mathlib
import PrimeRotations.Factor

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Uniqueness of the prime factorisation (odd primes)

* `left_prime_factor_unique` (U1) — two left divisors of norm `p` of the same `q ≢ 0 (mod p)`
  differ by a unit on the right.
* `factorization_unique` (U2) — two factorisations of a primitive `q` along the same ordered
  list of odd primes differ by "unit migration": `πᵢ' = conj ε_{i-1} * πᵢ * εᵢ`, `ε₀ = 1`.
* `rotation_factorization_unique` (U3) — the same for the rotation matrices.
-/

open Quaternion Matrix

namespace PrimeRotations

/-! ### A cancellation lemma over a field -/

/-- `W * (Y + conj Y) = tr(Y) • W`, componentwise. -/
theorem mul_add_star_eq {R : Type*} [CommRing R] (W Y : ℍ[R]) :
    (W * (Y + star Y)).re = 2 * Y.re * W.re ∧
    (W * (Y + star Y)).imI = 2 * Y.re * W.imI ∧
    (W * (Y + star Y)).imJ = 2 * Y.re * W.imJ ∧
    (W * (Y + star Y)).imK = 2 * Y.re * W.imK := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- The real part (reduced trace) is symmetric. -/
theorem re_mul_comm' {R : Type*} [CommRing R] (A B : ℍ[R]) : (A * B).re = (B * A).re := by
  simp only [Quaternion.re_mul]; ring

set_option linter.flexible false in
/-- If `W` kills both `R` and `conj P` on the right while `P * R ≠ 0`, then `W = 0`
(characteristic `≠ 2`).  This replaces a dimension count in `M₂(F_p)`. -/
theorem eq_zero_of_mul_eq_zero_of_mul_star {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (W P R : ℍ[F]) (h1 : W * R = 0) (h2' : W * star P = 0) (hQ : P * R ≠ 0) : W = 0 := by
  by_contra hW
  have hS : ∀ S : ℍ[F], (P * R * S).re = 0 := by
    intro S
    have a : W * (R * S * P) = 0 := by rw [← mul_assoc, ← mul_assoc, h1, zero_mul, zero_mul]
    have b : W * star (R * S * P) = 0 := by rw [star_mul, ← mul_assoc, h2', zero_mul]
    have hz : W * (R * S * P + star (R * S * P)) = 0 := by rw [mul_add, a, b, add_zero]
    obtain ⟨e0, e1, e2, e3⟩ := mul_add_star_eq W (R * S * P)
    rw [hz] at e0 e1 e2 e3
    have ht : (R * S * P).re = 0 := by
      by_contra ht
      apply hW
      have t0 : 2 * (R * S * P).re ≠ 0 := mul_ne_zero h2 ht
      exact Quaternion.ext _ _ ((mul_eq_zero.mp e0.symm).resolve_left t0)
        ((mul_eq_zero.mp e1.symm).resolve_left t0) ((mul_eq_zero.mp e2.symm).resolve_left t0)
        ((mul_eq_zero.mp e3.symm).resolve_left t0)
    rw [mul_assoc P R S, re_mul_comm' P (R * S)]
    exact ht
  apply hQ
  generalize P * R = Q at hS
  have s0 := hS ⟨1, 0, 0, 0⟩
  have s1 := hS ⟨0, 1, 0, 0⟩
  have s2 := hS ⟨0, 0, 1, 0⟩
  have s3 := hS ⟨0, 0, 0, 1⟩
  simp at s0 s1 s2 s3
  exact Quaternion.ext _ _ s0 s1 s2 s3

/-! ### U1: the left divisor of norm `p` is unique up to a unit -/

/-- **U1.** Let `p` be an odd prime and `q ≢ 0 (mod p)`.  If `q = π * r = π' * r'` with
`N(π) = N(π') = p`, then `π' = π * ε` for a unit `ε` (`N(ε) = 1`). -/
theorem left_prime_factor_unique (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (q π π' r r' : ℍ[ℤ])
    (hπ : normSq π = (p : ℤ)) (hπ' : normSq π' = (p : ℤ)) (h : q = π * r) (h' : q = π' * r')
    (hq : ¬ ((p : ℤ) ∣ q.re ∧ (p : ℤ) ∣ q.imI ∧ (p : ℤ) ∣ q.imJ ∧ (p : ℤ) ∣ q.imK)) :
    ∃ ε : ℍ[ℤ], normSq ε = 1 ∧ π' = π * ε := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have hP : normSq (red p π) = 0 := by rw [normSq_red, hπ]; simp
  have hP' : normSq (red p π') = 0 := by rw [normSq_red, hπ']; simp
  have hQ : red p π' * red p r' ≠ 0 := by
    rw [← red_mul, ← h']
    intro h0
    exact hq ((red_eq_zero_iff p q).mp h0)
  have hW : red p (star π * π') = 0 := by
    rw [red_mul, red_star]
    apply eq_zero_of_mul_eq_zero_of_mul_star h2 _ (red p π') (red p r') _ _ hQ
    · rw [mul_assoc, ← red_mul, ← h', h, red_mul, ← mul_assoc, Quaternion.star_mul_self, hP]
      simp
    · rw [mul_assoc, Quaternion.self_mul_star, hP']
      simp
  obtain ⟨ε, hε⟩ := exists_eq_mul_of_red p hp.ne_zero π π' hπ hW
  refine ⟨ε, ?_, hε⟩
  have hn := congrArg normSq hε
  rw [map_mul, hπ, hπ'] at hn
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact mul_left_cancel₀ hp0 (hn.symm.trans (mul_one _).symm)

/-! ### U2: uniqueness up to unit migration -/

/-- A right factor of a primitive quaternion is primitive. -/
theorem primitive_of_mul_left (a b : ℍ[ℤ]) (h : Primitive (a * b)) : Primitive b := by
  intro p' hp' hd
  apply h p' hp'
  rw [← red_eq_zero_iff] at hd ⊢
  rw [red_mul, hd, mul_zero]

/-- `π` and `π'` have the same odd prime norm. -/
def SamePrime (π π' : ℍ[ℤ]) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ normSq π = (p : ℤ) ∧ normSq π' = (p : ℤ)

/-- `UnitMigrate ε l l' δ`: the list `l'` is obtained from `l` by unit migration starting with
the unit `ε` and ending with the unit `δ`:
`l'ᵢ = conj ε_{i} * lᵢ * ε_{i+1}` with `ε₀ = ε`, `ε_k = δ`. -/
inductive UnitMigrate : ℍ[ℤ] → List ℍ[ℤ] → List ℍ[ℤ] → ℍ[ℤ] → Prop
  | nil (ε : ℍ[ℤ]) : UnitMigrate ε [] [] ε
  | cons (ε ε' π π' : ℍ[ℤ]) (l l' : List ℍ[ℤ]) (δ : ℍ[ℤ]) :
      normSq ε' = 1 → π' = star ε * π * ε' → UnitMigrate ε' l l' δ →
      UnitMigrate ε (π :: l) (π' :: l') δ

/-- Inductive core of U2. -/
theorem unitMigrate_aux : ∀ l l' : List ℍ[ℤ], List.Forall₂ SamePrime l l' →
    ∀ ε u u' : ℍ[ℤ], normSq ε = 1 → Primitive (l.prod * u) →
      l.prod * u = ε * (l'.prod * u') →
      ∃ δ : ℍ[ℤ], normSq δ = 1 ∧ UnitMigrate ε l l' δ ∧ u = δ * u' := by
  intro l l' hl
  induction hl with
  | nil =>
    intro ε u u' hε _ h
    exact ⟨ε, hε, .nil ε, by simpa using h⟩
  | @cons π π' t t' hab _ ih =>
    intro ε u u' hε hprim h
    obtain ⟨p, hp, hp2, hπ, hπ'⟩ := hab
    simp only [List.prod_cons, mul_assoc] at h hprim
    have hπε : normSq (ε * π') = (p : ℤ) := by rw [map_mul, hε, one_mul, hπ']
    obtain ⟨ε', hε', he⟩ := left_prime_factor_unique p hp hp2 (π * (t.prod * u)) π (ε * π')
      (t.prod * u) (t'.prod * u') hπ hπε rfl (by rw [h, mul_assoc]) (hprim p hp)
    have hπ0 : π ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hπ
      exact hp.ne_zero (by exact_mod_cast hπ.symm)
    have hr : t.prod * u = ε' * (t'.prod * u') := by
      apply mul_left_cancel₀ hπ0
      calc π * (t.prod * u) = ε * π' * (t'.prod * u') := by rw [h, mul_assoc]
        _ = π * ε' * (t'.prod * u') := by rw [he]
        _ = π * (ε' * (t'.prod * u')) := by rw [mul_assoc]
    obtain ⟨δ, hδ, hm, hu⟩ := ih ε' u u' hε' (primitive_of_mul_left _ _ hprim) hr
    refine ⟨δ, hδ, .cons ε ε' π π' t t' δ hε' ?_ hm, hu⟩
    rw [mul_assoc, ← he, ← mul_assoc, Quaternion.star_mul_self, hε, Quaternion.coe_one, one_mul]

/-- Unpack `UnitMigrate` into an explicit sequence of units. -/
theorem UnitMigrate.exists_units {ε δ : ℍ[ℤ]} {l l' : List ℍ[ℤ]} (h : UnitMigrate ε l l' δ)
    (hε : normSq ε = 1) :
    ∃ f : ℕ → ℍ[ℤ], f 0 = ε ∧ f l.length = δ ∧ (∀ i, normSq (f i) = 1) ∧
      l'.length = l.length ∧
      ∀ (i : ℕ) (h₁ : i < l.length) (h₂ : i < l'.length),
        l'[i] = star (f i) * l[i] * f (i + 1) := by
  induction h with
  | nil ε => exact ⟨fun _ => ε, rfl, rfl, fun _ => hε, rfl, fun i h₁ => absurd h₁ (by simp)⟩
  | cons ε ε' π π' l l' δ hε' hπ _ ih =>
    obtain ⟨g, g0, gl, gn, glen, gi⟩ := ih hε'
    refine ⟨fun i => Nat.casesOn i ε g, rfl, gl, ?_, by simp [glen], ?_⟩
    · intro i
      cases i
      · exact hε
      · exact gn _
    · intro i h₁ h₂
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [hπ, ← g0]
        rfl
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact gi i (by simpa using h₁) (by simpa using h₂)

/-- **U2: uniqueness up to unit migration.**  Let `q` be primitive and
`q = π₁ ⋯ π_k * u = π₁' ⋯ π_k' * u'` where `N(πᵢ) = N(πᵢ')` is an odd prime for every `i`
(`List.Forall₂ SamePrime l l'`).  Then there are units `ε₀ = 1, ε₁, …, ε_k` with
`πᵢ' = conj ε_{i-1} * πᵢ * εᵢ` (0-indexed below: `l'[i] = star (f i) * l[i] * f (i+1)`),
and `u = ε_k * u'`. -/
theorem factorization_unique (q : ℍ[ℤ]) (hq : Primitive q) (l l' : List ℍ[ℤ]) (u u' : ℍ[ℤ])
    (hl : List.Forall₂ SamePrime l l') (h : q = l.prod * u) (h' : q = l'.prod * u') :
    ∃ f : ℕ → ℍ[ℤ], f 0 = 1 ∧ (∀ i, normSq (f i) = 1) ∧ l'.length = l.length ∧
      (∀ (i : ℕ) (h₁ : i < l.length) (h₂ : i < l'.length),
        l'[i] = star (f i) * l[i] * f (i + 1)) ∧
      u = f l.length * u' := by
  obtain ⟨δ, hδ, hm, hu⟩ := unitMigrate_aux l l' hl 1 u u' (map_one _)
    (by rw [← h]; exact hq) (by rw [one_mul, ← h]; exact h')
  obtain ⟨f, f0, fl, fn, flen, fi⟩ := hm.exists_units (map_one _)
  exact ⟨f, f0, fn, flen, fi, by rw [fl]; exact hu⟩

/-! ### U3: the rotation version -/

/-- Conjugating the quaternion transposes the rotation matrix. -/
theorem rotQ_star (x : ℍ[ℤ]) : rotQ (star x) = (rotQ x)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotQ, rotInt] <;> ring

/-- The four rotations coming from unit quaternions: the identity and the three half-turns. -/
def IsUnitRot (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  M = 1 ∨ M = !![1, 0, 0; 0, -1, 0; 0, 0, -1] ∨
    M = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] ∨ M = !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- **U3.** Under the hypotheses of `factorization_unique`, the prime rotations are determined
up to unit rotations: there are `E₀ = 1, E₁, …, E_k`, each the identity or a half-turn, with
`rotQ πᵢ' = E_{i-1}ᵀ * rotQ πᵢ * Eᵢ`, and `rotQ u = E_k * rotQ u'`. -/
theorem rotation_factorization_unique (q : ℍ[ℤ]) (hq : Primitive q) (l l' : List ℍ[ℤ])
    (u u' : ℍ[ℤ]) (hl : List.Forall₂ SamePrime l l') (h : q = l.prod * u)
    (h' : q = l'.prod * u') :
    ∃ E : ℕ → Matrix (Fin 3) (Fin 3) ℤ, E 0 = 1 ∧ (∀ i, IsUnitRot (E i)) ∧
      l'.length = l.length ∧
      (∀ (i : ℕ) (h₁ : i < l.length) (h₂ : i < l'.length),
        rotQ l'[i] = (E i)ᵀ * rotQ l[i] * E (i + 1)) ∧
      rotQ u = E l.length * rotQ u' := by
  obtain ⟨f, f0, fn, flen, fi, fu⟩ := factorization_unique q hq l l' u u' hl h h'
  refine ⟨fun i => rotQ (f i), by change rotQ (f 0) = 1; rw [f0]; exact rotQ_one,
    fun i => rotQ_of_normSq_eq_one _ (fn i), flen, ?_, by rw [fu, rotQ_mul]⟩
  intro i h₁ h₂
  rw [fi i h₁ h₂, rotQ_mul, rotQ_mul, rotQ_star]

/-! ### Counting prime words: definition and kernel-checked instances

The number of primitive integer quaternions of norm `p ^ k` is `8 (p + 1) p ^ (k - 1)`, i.e.
`(p + 1) p ^ (k - 1)` up to the 8 units.  The general theorem is
`card_primQuatsOfNorm_prime_pow` in `Count3.lean` (and `ncard_rotQ_image_primSet` in
`RotLevel.lean` for rotations); the instances below are independent kernel computations. -/

/-- Integer quaternions of norm `n` that are not divisible by `p`. -/
def primQuatsOfNorm (p : ℤ) (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (quatsOfNorm n).filter fun q => ¬ (p ∣ q.1 ∧ p ∣ q.2.1 ∧ p ∣ q.2.2.1 ∧ p ∣ q.2.2.2)

theorem card_primQuats_three_sq : (primQuatsOfNorm 3 (3 ^ 2)).card = 8 * ((3 + 1) * 3) := by
  decide +kernel
theorem card_primQuats_five_sq : (primQuatsOfNorm 5 (5 ^ 2)).card = 8 * ((5 + 1) * 5) := by
  decide +kernel
theorem card_primQuats_three_cube :
    (primQuatsOfNorm 3 (3 ^ 3)).card = 8 * ((3 + 1) * 3 ^ 2) := by
  decide +kernel

end PrimeRotations
