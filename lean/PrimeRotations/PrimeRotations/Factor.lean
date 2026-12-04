import Mathlib
import PrimeRotations.Count

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Factorisation of integer quaternions into prime-norm pieces

* `exists_prime_norm_conj_mul` — the peeling lemma: for an odd prime `p ∣ N(q)` with
  `q ≢ 0 (mod p)` there is `π` with `N(π) = p` and `conj π * q ≡ 0 (mod p)`.
* `exists_prime_left_factor` — hence `q = π * r` (also for `p = 2`).
* `exists_factorization` — every primitive `q` is `π₁ * … * π_k * u` with each `N(πᵢ)` prime
  and `N(u) = 1`; `exists_rotation_factorization` is the statement for rotation matrices.

The proof of the peeling lemma is a pigeonhole (Thue-style) argument in the box `[0, √p]⁴`
followed by a descent from norm `2p` or `3p` to norm `p`; no measure theory is used.
-/

open Quaternion

namespace PrimeRotations

/-! ### Generic quaternion identities -/

/-- `x * (conj x * y) = N(x) • y`, componentwise, over any commutative ring. -/
theorem mul_star_mul_eq {R : Type*} [CommRing R] (x y : ℍ[R]) :
    (x * (star x * y)).re = normSq x * y.re ∧
    (x * (star x * y)).imI = normSq x * y.imI ∧
    (x * (star x * y)).imJ = normSq x * y.imJ ∧
    (x * (star x * y)).imK = normSq x * y.imK := by
  simp only [Quaternion.normSq_def']
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- Over a field, a quaternion of non-zero norm can be cancelled. -/
theorem eq_zero_of_star_mul_eq_zero {F : Type*} [Field F] (x w : ℍ[F])
    (hn : normSq x ≠ 0) (h : star x * w = 0) : w = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := mul_star_mul_eq x w
  rw [h, mul_zero] at h0 h1 h2 h3
  have e0 : w.re = 0 := (mul_eq_zero.mp h0.symm).resolve_left hn
  have e1 : w.imI = 0 := (mul_eq_zero.mp h1.symm).resolve_left hn
  have e2 : w.imJ = 0 := (mul_eq_zero.mp h2.symm).resolve_left hn
  have e3 : w.imK = 0 := (mul_eq_zero.mp h3.symm).resolve_left hn
  exact Quaternion.ext _ _ e0 e1 e2 e3

/-! ### Reduction modulo `n` -/

/-- Reduce an integer quaternion modulo `n`. -/
def red (n : ℕ) (x : ℍ[ℤ]) : ℍ[ZMod n] := ⟨x.re, x.imI, x.imJ, x.imK⟩

@[simp] theorem red_re (n : ℕ) (x : ℍ[ℤ]) : (red n x).re = x.re := rfl
@[simp] theorem red_imI (n : ℕ) (x : ℍ[ℤ]) : (red n x).imI = x.imI := rfl
@[simp] theorem red_imJ (n : ℕ) (x : ℍ[ℤ]) : (red n x).imJ = x.imJ := rfl
@[simp] theorem red_imK (n : ℕ) (x : ℍ[ℤ]) : (red n x).imK = x.imK := rfl

theorem red_mul (n : ℕ) (x y : ℍ[ℤ]) : red n (x * y) = red n x * red n y := by
  ext <;> simp

theorem red_star (n : ℕ) (x : ℍ[ℤ]) : red n (star x) = star (red n x) := by
  ext <;> simp

theorem red_sub (n : ℕ) (x y : ℍ[ℤ]) : red n (x - y) = red n x - red n y := by
  ext <;> simp

/-- `red n x = 0` iff `n` divides all four coordinates of `x`. -/
theorem red_eq_zero_iff (n : ℕ) (x : ℍ[ℤ]) :
    red n x = 0 ↔ (n : ℤ) ∣ x.re ∧ (n : ℤ) ∣ x.imI ∧ (n : ℤ) ∣ x.imJ ∧ (n : ℤ) ∣ x.imK := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    exact ⟨congrArg (fun z => z.re) h, congrArg (fun z => z.imI) h, congrArg (fun z => z.imJ) h,
      congrArg (fun z => z.imK) h⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact Quaternion.ext _ _ h0 h1 h2 h3

theorem normSq_red (n : ℕ) (x : ℍ[ℤ]) : normSq (red n x) = ((normSq x : ℤ) : ZMod n) := by
  simp [Quaternion.normSq_def']

/-! ### The left annihilator of `q` mod `p` has index at most `p²` -/

/-- If `Q ≠ 0` has norm `0` over a field of characteristic `≠ 2`, there is a map `ψ` to `F × F`
whose fibres differ by elements `Z` with `conj Z * Q = 0`. -/
theorem exists_psi {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (Q : ℍ[F]) (hQ0 : Q ≠ 0)
    (hN : normSq Q = 0) :
    ∃ ψ : ℍ[F] → F × F, ∀ X X', ψ X = ψ X' → star (X - X') * Q = 0 := by
  have hstar : star Q * Q = 0 := by
    rw [Quaternion.star_mul_self, hN]; rfl
  have hN' : Q.re ^ 2 + Q.imI ^ 2 + Q.imJ ^ 2 + Q.imK ^ 2 = 0 := by
    rw [← Quaternion.normSq_def']; exact hN
  have hcase : Q.re ^ 2 + Q.imI ^ 2 ≠ 0 ∨ Q.re ^ 2 + Q.imJ ^ 2 ≠ 0 ∨ Q.re ^ 2 + Q.imK ^ 2 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h1, h2', h3⟩ := h
    have ha : Q.re = 0 := by
      have : 2 * Q.re ^ 2 = 0 := by linear_combination h1 + h2' + h3 - hN'
      simpa [h2] using this
    rw [ha] at h1 h2' h3
    have hb : Q.imI = 0 := by simpa using h1
    have hc : Q.imJ = 0 := by simpa using h2'
    have hd : Q.imK = 0 := by simpa using h3
    exact hQ0 (Quaternion.ext _ _ ha hb hc hd)
  have fin : ∀ X X' T T' : ℍ[F], X - X' = Q * (T - T') → star (X - X') * Q = 0 := by
    intro X X' T T' hZ
    rw [hZ, star_mul, mul_assoc, hstar, mul_zero]
  rcases hcase with hD | hD | hD
  · obtain ⟨T, hT⟩ : ∃ T : ℍ[F] → ℍ[F], ∀ X : ℍ[F],
        (T X).re = (Q.re * X.re + Q.imI * X.imI) / (Q.re ^ 2 + Q.imI ^ 2) ∧
        (T X).imI = (-Q.imI * X.re + Q.re * X.imI) / (Q.re ^ 2 + Q.imI ^ 2) ∧
        (T X).imJ = 0 ∧
        (T X).imK = 0 :=
      ⟨fun X => ⟨(Q.re * X.re + Q.imI * X.imI) / (Q.re ^ 2 + Q.imI ^ 2), (-Q.imI * X.re + Q.re * X.imI) / (Q.re ^ 2 + Q.imI ^ 2), 0, 0⟩, fun X => ⟨rfl, rfl, rfl, rfl⟩⟩
    refine ⟨fun X => ((X - Q * T X).imJ, (X - Q * T X).imK),
      fun X X' h => fin X X' (T X) (T X') ?_⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    obtain ⟨a0, a1, a2, a3⟩ := hT X
    obtain ⟨b0, b1, b2, b3⟩ := hT X'
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h1 h2
    ext
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        a0, a1, a2, a3, b0, b1, b2, b3]
      field_simp
      ring
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        a0, a1, a2, a3, b0, b1, b2, b3]
      field_simp
      ring
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      linear_combination h1
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      linear_combination h2
  · obtain ⟨T, hT⟩ : ∃ T : ℍ[F] → ℍ[F], ∀ X : ℍ[F],
        (T X).re = (Q.re * X.re + Q.imJ * X.imJ) / (Q.re ^ 2 + Q.imJ ^ 2) ∧
        (T X).imI = 0 ∧
        (T X).imJ = (-Q.imJ * X.re + Q.re * X.imJ) / (Q.re ^ 2 + Q.imJ ^ 2) ∧
        (T X).imK = 0 :=
      ⟨fun X => ⟨(Q.re * X.re + Q.imJ * X.imJ) / (Q.re ^ 2 + Q.imJ ^ 2), 0, (-Q.imJ * X.re + Q.re * X.imJ) / (Q.re ^ 2 + Q.imJ ^ 2), 0⟩, fun X => ⟨rfl, rfl, rfl, rfl⟩⟩
    refine ⟨fun X => ((X - Q * T X).imI, (X - Q * T X).imK),
      fun X X' h => fin X X' (T X) (T X') ?_⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    obtain ⟨a0, a1, a2, a3⟩ := hT X
    obtain ⟨b0, b1, b2, b3⟩ := hT X'
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h1 h2
    ext
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        a0, a1, a2, a3, b0, b1, b2, b3]
      field_simp
      ring
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      linear_combination h1
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        a0, a1, a2, a3, b0, b1, b2, b3]
      field_simp
      ring
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      linear_combination h2
  · obtain ⟨T, hT⟩ : ∃ T : ℍ[F] → ℍ[F], ∀ X : ℍ[F],
        (T X).re = (Q.re * X.re + Q.imK * X.imK) / (Q.re ^ 2 + Q.imK ^ 2) ∧
        (T X).imI = 0 ∧
        (T X).imJ = 0 ∧
        (T X).imK = (-Q.imK * X.re + Q.re * X.imK) / (Q.re ^ 2 + Q.imK ^ 2) :=
      ⟨fun X => ⟨(Q.re * X.re + Q.imK * X.imK) / (Q.re ^ 2 + Q.imK ^ 2), 0, 0, (-Q.imK * X.re + Q.re * X.imK) / (Q.re ^ 2 + Q.imK ^ 2)⟩, fun X => ⟨rfl, rfl, rfl, rfl⟩⟩
    refine ⟨fun X => ((X - Q * T X).imI, (X - Q * T X).imJ),
      fun X X' h => fin X X' (T X) (T X') ?_⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    obtain ⟨a0, a1, a2, a3⟩ := hT X
    obtain ⟨b0, b1, b2, b3⟩ := hT X'
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h1 h2
    ext
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        a0, a1, a2, a3, b0, b1, b2, b3]
      field_simp
      ring
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      linear_combination h1
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      linear_combination h2
    · simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        a0, a1, a2, a3, b0, b1, b2, b3]
      field_simp
      ring

/-! ### Pigeonhole: a short non-zero vector in the lattice -/

/-- A 4-tuple as an integer quaternion. -/
def ofTuple (t : ℤ × ℤ × ℤ × ℤ) : ℍ[ℤ] := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- Thue-style pigeonhole: there is a non-zero `x` with all coordinates at most `√p` in absolute
value and `conj x * q ≡ 0 (mod p)`. -/
theorem exists_small (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (q : ℍ[ℤ])
    (hN : (p : ℤ) ∣ normSq q) (hq : red p q ≠ 0) :
    ∃ x : ℍ[ℤ], x ≠ 0 ∧ |x.re| ≤ (Nat.sqrt p : ℤ) ∧ |x.imI| ≤ (Nat.sqrt p : ℤ) ∧
      |x.imJ| ≤ (Nat.sqrt p : ℤ) ∧ |x.imK| ≤ (Nat.sqrt p : ℤ) ∧ red p (star x * q) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    have := (Fact.out : p.Prime).two_le
    omega
  have hNQ : normSq (red p q) = 0 := by
    rw [normSq_red]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hN
  obtain ⟨ψ, hψ⟩ := exists_psi h2 (red p q) hq hNQ
  have hB : (Finset.Icc (0 : ℤ) (Nat.sqrt p : ℤ)).card = Nat.sqrt p + 1 := by
    simp
  have hcard : (Finset.univ : Finset (ZMod p × ZMod p)).card <
      (Finset.Icc (0 : ℤ) (Nat.sqrt p : ℤ) ×ˢ Finset.Icc (0 : ℤ) (Nat.sqrt p : ℤ) ×ˢ
        Finset.Icc (0 : ℤ) (Nat.sqrt p : ℤ) ×ˢ Finset.Icc (0 : ℤ) (Nat.sqrt p : ℤ)).card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_product, hB, Finset.card_univ,
      Fintype.card_prod, ZMod.card]
    have h := Nat.lt_succ_sqrt p
    calc p * p < ((Nat.sqrt p + 1) * (Nat.sqrt p + 1)) * ((Nat.sqrt p + 1) * (Nat.sqrt p + 1)) :=
          Nat.mul_lt_mul'' h h
      _ = _ := by ring
  obtain ⟨s, hs, t, ht, hne, hst⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun t => ψ (red p (ofTuple t))) (fun _ _ => Finset.mem_univ _)
  obtain ⟨s0, s1, s2, s3⟩ := s
  obtain ⟨t0, t1, t2, t3⟩ := t
  simp only [Finset.mem_product, Finset.mem_Icc] at hs ht
  refine ⟨ofTuple (s0, s1, s2, s3) - ofTuple (t0, t1, t2, t3), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hne
    have e0 : s0 - t0 = 0 := congrArg (fun z => z.re) h
    have e1 : s1 - t1 = 0 := congrArg (fun z => z.imI) h
    have e2 : s2 - t2 = 0 := congrArg (fun z => z.imJ) h
    have e3 : s3 - t3 = 0 := congrArg (fun z => z.imK) h
    simp only [Prod.mk.injEq]
    omega
  · change |s0 - t0| ≤ _
    rw [abs_le]; omega
  · change |s1 - t1| ≤ _
    rw [abs_le]; omega
  · change |s2 - t2| ≤ _
    rw [abs_le]; omega
  · change |s3 - t3| ≤ _
    rw [abs_le]; omega
  · rw [red_mul, red_star, red_sub]
    exact hψ _ _ hst

/-! ### Descent tools -/

/-- If `x = y * v` with `p ∤ N(v)` and `conj x * q ≡ 0`, then `conj y * q ≡ 0 (mod p)`. -/
theorem descent (p : ℕ) [Fact p.Prime] (q x y v : ℍ[ℤ]) (hxy : x = y * v)
    (hv : ¬ (p : ℤ) ∣ normSq v) (h : red p (star x * q) = 0) : red p (star y * q) = 0 := by
  have hne : normSq (red p v) ≠ 0 := by
    rw [normSq_red, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hv
  rw [hxy, star_mul, mul_assoc, red_mul, red_star] at h
  exact eq_zero_of_star_mul_eq_zero _ _ hne h

/-- If `N(π) = n ≠ 0` and `conj π * q ≡ 0 (mod n)` then `π` is a left factor of `q`. -/
theorem exists_eq_mul_of_red (n : ℕ) (hn : n ≠ 0) (π q : ℍ[ℤ]) (hπ : normSq π = (n : ℤ))
    (h : red n (star π * q) = 0) : ∃ r : ℍ[ℤ], q = π * r := by
  rw [red_eq_zero_iff] at h
  obtain ⟨k0, k1, k2, k3⟩ := mul_star_mul_eq π q
  rw [hπ] at k0 k1 k2 k3
  generalize star π * q = s at h k0 k1 k2 k3
  obtain ⟨⟨r0, h0⟩, ⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩⟩ := h
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  refine ⟨⟨r0, r1, r2, r3⟩, ?_⟩
  ext
  · apply mul_left_cancel₀ hn'
    rw [← k0]
    simp only [Quaternion.re_mul, h0, h1, h2, h3]
    ring
  · apply mul_left_cancel₀ hn'
    rw [← k1]
    simp only [Quaternion.imI_mul, h0, h1, h2, h3]
    ring
  · apply mul_left_cancel₀ hn'
    rw [← k2]
    simp only [Quaternion.imJ_mul, h0, h1, h2, h3]
    ring
  · apply mul_left_cancel₀ hn'
    rw [← k3]
    simp only [Quaternion.imK_mul, h0, h1, h2, h3]
    ring

private theorem sq_parity (a : ℤ) : ∃ s, a ^ 2 = a + 2 * s := by
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self a
  exact ⟨k, by linear_combination hk⟩

/-- **Norm-2 peeling.** If `N(q)` is even then one of `1+i`, `1+j`, `1+k` is a left factor
of `q`. -/
theorem exists_left_factor_two (q : ℍ[ℤ]) (h : Even (normSq q)) :
    ∃ u r : ℍ[ℤ], normSq u = 2 ∧ q = u * r := by
  obtain ⟨t, ht⟩ := h
  rw [Quaternion.normSq_def'] at ht
  obtain ⟨sa, ha⟩ := sq_parity q.re
  obtain ⟨sb, hb⟩ := sq_parity q.imI
  obtain ⟨sc, hc⟩ := sq_parity q.imJ
  obtain ⟨sd, hd⟩ := sq_parity q.imK
  rw [ha, hb, hc, hd] at ht
  have hcase : ((q.re - q.imI) % 2 = 0 ∧ (q.imJ - q.imK) % 2 = 0) ∨
      ((q.re - q.imJ) % 2 = 0 ∧ (q.imI - q.imK) % 2 = 0) ∨
      ((q.re - q.imK) % 2 = 0 ∧ (q.imI - q.imJ) % 2 = 0) := by omega
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨1, 1, 0, 0⟩, ⟨(q.re + q.imI) / 2, (q.imI - q.re) / 2, (q.imJ + q.imK) / 2,
      (q.imK - q.imJ) / 2⟩, by simp [Quaternion.normSq_def'], ?_⟩
    ext <;> simp <;> omega
  · refine ⟨⟨1, 0, 1, 0⟩, ⟨(q.re + q.imJ) / 2, (q.imI - q.imK) / 2, (q.imJ - q.re) / 2,
      (q.imK + q.imI) / 2⟩, by simp [Quaternion.normSq_def'], ?_⟩
    ext <;> simp <;> omega
  · refine ⟨⟨1, 0, 0, 1⟩, ⟨(q.re + q.imK) / 2, (q.imI + q.imJ) / 2, (q.imJ - q.imI) / 2,
      (q.imK - q.re) / 2⟩, by simp [Quaternion.normSq_def'], ?_⟩
    ext <;> simp <;> omega

/-! ### The peeling lemma -/

/-- Core of the peeling lemma, by strong induction on `p` (the case `N(x) = 3p` of the descent
uses the lemma for the prime `3 < p`). -/
theorem peel_aux : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q : ℍ[ℤ], (p : ℤ) ∣ normSq q → red p q ≠ 0 →
    ∃ π : ℍ[ℤ], normSq π = (p : ℤ) ∧ red p (star π * q) = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp hp2 q hN hq
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx0, b0, b1, b2, b3, hx⟩ := exists_small p hp2 q hN hq
  have hm0 : (0 : ℤ) ≤ (Nat.sqrt p : ℤ) := Int.natCast_nonneg _
  have hmp : (Nat.sqrt p : ℤ) * (Nat.sqrt p : ℤ) < p := by
    have h1 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    have h2 : Nat.sqrt p * Nat.sqrt p ≠ p := by
      intro h
      have hd : Nat.sqrt p ∣ p := Dvd.intro _ h
      have h2le := hp.two_le
      rcases hp.eq_one_or_self_of_dvd _ hd with h' | h'
      · rw [h'] at h; omega
      · rw [h'] at h; nlinarith
    have : Nat.sqrt p * Nat.sqrt p < p := lt_of_le_of_ne h1 h2
    exact_mod_cast this
  have hn_le : normSq x ≤ 4 * ((Nat.sqrt p : ℤ) * (Nat.sqrt p : ℤ)) := by
    rw [Quaternion.normSq_def']
    have s0 := sq_le_sq' (neg_le_of_abs_le b0) (le_of_abs_le b0)
    have s1 := sq_le_sq' (neg_le_of_abs_le b1) (le_of_abs_le b1)
    have s2 := sq_le_sq' (neg_le_of_abs_le b2) (le_of_abs_le b2)
    have s3 := sq_le_sq' (neg_le_of_abs_le b3) (le_of_abs_le b3)
    nlinarith
  have hn_pos : 0 < normSq x :=
    lt_of_le_of_ne Quaternion.normSq_nonneg
      (fun h => hx0 (Quaternion.normSq_eq_zero.mp h.symm))
  have hpn : (p : ℤ) ∣ normSq x := by
    by_contra hnd
    have hne : normSq (red p x) ≠ 0 := by
      rw [normSq_red, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hnd
    apply hq
    apply eq_zero_of_star_mul_eq_zero (red p x) _ hne
    rw [← red_star, ← red_mul]; exact hx
  obtain ⟨k, hk⟩ := hpn
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hp_pos.le (neg_nonneg.mpr h)]
  have hk4 : k < 4 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hp_pos.le]
  have finish : ∀ y v : ℍ[ℤ], x = y * v → ¬ (p : ℤ) ∣ normSq v → normSq v = k →
      ∃ π : ℍ[ℤ], normSq π = (p : ℤ) ∧ red p (star π * q) = 0 := by
    intro y v hxy hv hvk
    refine ⟨y, ?_, descent p q x y v hxy hv hx⟩
    have h1 : normSq x = normSq y * normSq v := by rw [hxy, map_mul]
    rw [hk, hvk] at h1
    exact (mul_right_cancel₀ hk0.ne' h1).symm
  interval_cases k
  · exact ⟨x, by rw [hk, mul_one], hx⟩
  · -- `N(x) = 2p`: split off a factor of norm 2 on the right
    obtain ⟨u, r, hu, hr⟩ := exists_left_factor_two (star x)
      (by rw [Quaternion.normSq_star, hk]; exact ⟨p, by ring⟩)
    refine finish (star r) (star u) ?_ ?_ (by rw [Quaternion.normSq_star, hu])
    · rw [← star_mul, ← hr, star_star]
    · rw [Quaternion.normSq_star, hu]
      intro hd
      have h' : p ∣ 2 := by exact_mod_cast hd
      have := Nat.le_of_dvd (by norm_num) h'
      have := hp.two_le
      omega
  · -- `N(x) = 3p`: split off a factor of norm 3 on the right, using the lemma for `3 < p`
    have hp3 : p ≠ 3 := by
      intro h3
      have h3' : (p : ℤ) = 3 := by exact_mod_cast h3
      have hm1 : (Nat.sqrt p : ℤ) ≤ 1 := by
        by_contra h
        push Not at h
        nlinarith
      nlinarith
    have h3lt : 3 < p := by have := hp.two_le; omega
    have hred3 : red 3 (star x) ≠ 0 := by
      intro h0
      rw [red_eq_zero_iff] at h0
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h0
      have e : normSq x = 9 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
        rw [← Quaternion.normSq_star, Quaternion.normSq_def', ha, hb, hc, hd]
        push_cast
        ring
      have e' : (p : ℤ) = 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by linarith
      have h3p : ((3 : ℕ) : ℤ) ∣ (p : ℤ) := ⟨_, e'⟩
      have h3p' : 3 ∣ p := by exact_mod_cast h3p
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p').symm
    obtain ⟨π3, hπ3, hπ3'⟩ := ih 3 h3lt Nat.prime_three (by norm_num) (star x)
      (by rw [Quaternion.normSq_star, hk]; exact ⟨p, by push_cast; ring⟩) hred3
    obtain ⟨r, hr⟩ := exists_eq_mul_of_red 3 (by norm_num) π3 (star x) hπ3 hπ3'
    refine finish (star r) (star π3) ?_ ?_ (by rw [Quaternion.normSq_star, hπ3]; norm_num)
    · rw [← star_mul, ← hr, star_star]
    · rw [Quaternion.normSq_star, hπ3]
      intro hd
      have h' : p ∣ 3 := by exact_mod_cast hd
      have := Nat.le_of_dvd (by norm_num) h'
      omega

/-- **Peeling lemma.** Let `p` be an odd prime and `q` an integer quaternion with `p ∣ N(q)`
and `q ≢ 0 (mod p)`.  Then there is `π` with `N(π) = p` and `conj π * q ≡ 0 (mod p)`
componentwise. -/
theorem exists_prime_norm_conj_mul (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (q : ℍ[ℤ])
    (hN : (p : ℤ) ∣ normSq q)
    (hq : ¬ ((p : ℤ) ∣ q.re ∧ (p : ℤ) ∣ q.imI ∧ (p : ℤ) ∣ q.imJ ∧ (p : ℤ) ∣ q.imK)) :
    ∃ π : ℍ[ℤ], normSq π = (p : ℤ) ∧
      (p : ℤ) ∣ (star π * q).re ∧ (p : ℤ) ∣ (star π * q).imI ∧
      (p : ℤ) ∣ (star π * q).imJ ∧ (p : ℤ) ∣ (star π * q).imK := by
  obtain ⟨π, h1, h2⟩ := peel_aux p hp hp2 q hN (fun h => hq ((red_eq_zero_iff p q).mp h))
  exact ⟨π, h1, (red_eq_zero_iff p _).mp h2⟩

/-- **Peeling, factor form** (any prime, including 2): if `p ∣ N(q)` and `q ≢ 0 (mod p)` then
`q = π * r` with `N(π) = p`. -/
theorem exists_prime_left_factor (p : ℕ) (hp : p.Prime) (q : ℍ[ℤ])
    (hN : (p : ℤ) ∣ normSq q)
    (hq : ¬ ((p : ℤ) ∣ q.re ∧ (p : ℤ) ∣ q.imI ∧ (p : ℤ) ∣ q.imJ ∧ (p : ℤ) ∣ q.imK)) :
    ∃ π r : ℍ[ℤ], normSq π = (p : ℤ) ∧ q = π * r := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨k, hk⟩ := hN
    obtain ⟨u, r, hu, hr⟩ := exists_left_factor_two q ⟨k, by rw [hk]; push_cast; ring⟩
    exact ⟨u, r, by rw [hu]; rfl, hr⟩
  · obtain ⟨π, h1, h2⟩ := peel_aux p hp hp2 q hN (fun h => hq ((red_eq_zero_iff p q).mp h))
    obtain ⟨r, hr⟩ := exists_eq_mul_of_red p hp.ne_zero π q h1 h2
    exact ⟨π, r, h1, hr⟩

/-! ### Full factorisation -/

/-- `q` is primitive: no prime divides all four coordinates. -/
def Primitive (q : ℍ[ℤ]) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ q.re ∧ (p : ℤ) ∣ q.imI ∧ (p : ℤ) ∣ q.imJ ∧ (p : ℤ) ∣ q.imK)

/-- Coordinates with gcd 1 give a primitive quaternion. -/
theorem primitive_of_gcd (q : ℍ[ℤ])
    (h : Int.gcd (Int.gcd q.re q.imI) (Int.gcd q.imJ q.imK) = 1) : Primitive q := by
  rintro p hp ⟨h0, h1, h2, h3⟩
  have ha : (p : ℤ) ∣ (Int.gcd q.re q.imI : ℤ) := Int.dvd_coe_gcd h0 h1
  have hb : (p : ℤ) ∣ (Int.gcd q.imJ q.imK : ℤ) := Int.dvd_coe_gcd h2 h3
  have hc : (p : ℤ) ∣ (Int.gcd (Int.gcd q.re q.imI) (Int.gcd q.imJ q.imK) : ℤ) :=
    Int.dvd_coe_gcd ha hb
  rw [h] at hc
  have hd : p ∣ 1 := by exact_mod_cast hc
  exact hp.one_lt.ne' (Nat.dvd_one.mp hd)

private theorem exists_factorization_aux : ∀ n : ℕ, ∀ q : ℍ[ℤ], Primitive q →
    (normSq q).toNat = n →
    ∃ (l : List ℍ[ℤ]) (u : ℍ[ℤ]), (∀ π ∈ l, ∃ p : ℕ, p.Prime ∧ normSq π = (p : ℤ)) ∧
      normSq u = 1 ∧ q = l.prod * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q hq hn
  by_cases h1 : normSq q = 1
  · exact ⟨[], q, by simp, h1, by simp⟩
  have hnn : 0 ≤ normSq q := Quaternion.normSq_nonneg
  have hcast : (n : ℤ) = normSq q := by rw [← hn]; exact Int.toNat_of_nonneg hnn
  have hq0 : normSq q ≠ 0 := by
    intro h0
    have hz := Quaternion.normSq_eq_zero.mp h0
    exact hq 2 Nat.prime_two (by simp [hz])
  have hn1 : n ≠ 1 := by
    intro h
    apply h1
    rw [← hcast, h]; rfl
  have hp := Nat.minFac_prime hn1
  have hdvd : ((n.minFac : ℕ) : ℤ) ∣ normSq q := by
    rw [← hcast]; exact_mod_cast Nat.minFac_dvd n
  obtain ⟨π, r, hπ, hr⟩ := exists_prime_left_factor n.minFac hp q hdvd (hq _ hp)
  have hnorm : normSq q = n.minFac * normSq r := by rw [hr, map_mul, hπ]
  have hr_prim : Primitive r := by
    intro p' hp' hd
    apply hq p' hp'
    rw [← red_eq_zero_iff] at hd ⊢
    rw [hr, red_mul, hd, mul_zero]
  have hrpos : 0 < normSq r :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (fun h => hq0 (by rw [hnorm, ← h, mul_zero]))
  have hlt : (normSq r).toNat < n := by
    have h2 : (2 : ℤ) ≤ n.minFac := by exact_mod_cast hp.two_le
    have : ((normSq r).toNat : ℤ) < n := by
      rw [Int.toNat_of_nonneg hrpos.le, hcast, hnorm]; nlinarith
    exact_mod_cast this
  obtain ⟨l, u, hl, hu, hlu⟩ := ih _ hlt r hr_prim rfl
  refine ⟨π :: l, u, ?_, hu, ?_⟩
  · intro π' hπ'
    rcases List.mem_cons.mp hπ' with rfl | h
    · exact ⟨_, hp, hπ⟩
    · exact hl _ h
  · rw [List.prod_cons, mul_assoc, ← hlu, hr]

/-- **Factorisation into prime-norm quaternions.** Every primitive integer quaternion is
`π₁ * π₂ * … * π_k * u` with every `N(πᵢ)` prime and `u` a unit (`N(u) = 1`).
No parity assumption on `N(q)` is needed. -/
theorem exists_factorization (q : ℍ[ℤ]) (hq : Primitive q) :
    ∃ (l : List ℍ[ℤ]) (u : ℍ[ℤ]), (∀ π ∈ l, ∃ p : ℕ, p.Prime ∧ normSq π = (p : ℤ)) ∧
      normSq u = 1 ∧ q = l.prod * u :=
  exists_factorization_aux _ q hq rfl

/-- In such a factorisation the norms of the factors multiply to `N(q)`. -/
theorem prod_normSq_of_factorization (l : List ℍ[ℤ]) (u q : ℍ[ℤ]) (hu : normSq u = 1)
    (h : q = l.prod * u) : (l.map normSq).prod = normSq q := by
  rw [h, map_mul, hu, mul_one, map_list_prod]

/-- `rotQ` of a product of a list is the product of the rotation matrices. -/
theorem rotQ_list_prod (l : List ℍ[ℤ]) : rotQ l.prod = (l.map rotQ).prod :=
  map_list_prod rotQHom l

/-- **Every primitive integer-quaternion rotation is a product of prime rotations** times the
rotation of a unit quaternion; the norms of the prime pieces multiply to `N(q)`. -/
theorem exists_rotation_factorization (q : ℍ[ℤ]) (hq : Primitive q) :
    ∃ (l : List ℍ[ℤ]) (u : ℍ[ℤ]), (∀ π ∈ l, ∃ p : ℕ, p.Prime ∧ normSq π = (p : ℤ)) ∧
      normSq u = 1 ∧ (l.map normSq).prod = normSq q ∧
      rotQ q = (l.map rotQ).prod * rotQ u := by
  obtain ⟨l, u, hl, hu, hlu⟩ := exists_factorization q hq
  exact ⟨l, u, hl, hu, prod_normSq_of_factorization l u q hu hlu,
    by rw [hlu, rotQ_mul, rotQ_list_prod]⟩

/-- The rotation of a unit quaternion is the identity or one of the three half-turns
(`±1, ±i, ±j, ±k` give only these four matrices). -/
theorem rotQ_of_normSq_eq_one (u : ℍ[ℤ]) (h : normSq u = 1) :
    rotQ u = 1 ∨ rotQ u = !![1, 0, 0; 0, -1, 0; 0, 0, -1] ∨
      rotQ u = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] ∨ rotQ u = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  rw [Quaternion.normSq_def'] at h
  have ha : -1 ≤ u.re ∧ u.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  have hb : -1 ≤ u.imI ∧ u.imI ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.imJ, sq_nonneg u.imK]
  have hc : -1 ≤ u.imJ ∧ u.imJ ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.imI, sq_nonneg u.imK]
  have hd : -1 ≤ u.imK ∧ u.imK ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.imI, sq_nonneg u.imJ]
  unfold rotQ
  generalize u.re = a at *
  generalize u.imI = b at *
  generalize u.imJ = c at *
  generalize u.imK = d at *
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    revert h <;> decide

end PrimeRotations
