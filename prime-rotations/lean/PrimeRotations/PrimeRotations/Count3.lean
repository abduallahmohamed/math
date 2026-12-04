import Mathlib
import PrimeRotations.Count2

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedVariables false
set_option linter.style.show false

/-!
# Counting primitive integer quaternions of norm `p ^ k`

For an odd prime `p` and `k ≥ 1` there are exactly `8 (p + 1) p ^ (k - 1)` primitive integer
quaternions of norm `p ^ k` (`card_primQuatsOfNorm_prime_pow`, `ncard_primitive_prime_pow`).

* Step `p ^ k → p ^ (k + 1)` (`primSet_step`): double counting of pairs `(π, r)` using
  uniqueness of the left prime factor and `backtrack_orbit`.
* Base case (`ncard_normSet_prime`): double counting of pairs `(π, x)` with
  `conj π̄ * x = 0` in `ℍ[ZMod p]`, plus the point count `p³ + p² - p` of the quadric
  `x₀² + x₁² + x₂² + x₃² = 0` over `ZMod p`.
-/

open Quaternion

namespace PrimeRotations

/-! ### Sets of quaternions of given norm, and the bridge to tuples -/

theorem ofTuple_injective : Function.Injective ofTuple := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  have e0 : a = a' := congrArg (fun z => z.re) h
  have e1 : b = b' := congrArg (fun z => z.imI) h
  have e2 : c = c' := congrArg (fun z => z.imJ) h
  have e3 : d = d' := congrArg (fun z => z.imK) h
  rw [e0, e1, e2, e3]

theorem normSq_ofTuple (t : ℤ × ℤ × ℤ × ℤ) : normSq (ofTuple t) = normT t := by
  simp [ofTuple, normT, qnorm, Quaternion.normSq_def']

/-- Integer quaternions of norm `n`. -/
def normSet (n : ℕ) : Set ℍ[ℤ] := {q | normSq q = (n : ℤ)}

theorem mem_normSet (n : ℕ) (q : ℍ[ℤ]) : q ∈ normSet n ↔ normSq q = (n : ℤ) := Iff.rfl

theorem normSet_eq_image (n : ℕ) :
    normSet n = ofTuple '' (↑(quatsOfNorm n) : Set (ℤ × ℤ × ℤ × ℤ)) := by
  ext q
  rw [mem_normSet, Set.mem_image]
  constructor
  · intro h
    exact ⟨(q.re, q.imI, q.imJ, q.imK),
      Finset.mem_coe.mpr ((mem_quatsOfNorm n _).mpr (by rw [← normSq_ofTuple]; exact h)), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rw [normSq_ofTuple]
    exact (mem_quatsOfNorm n t).mp (Finset.mem_coe.mp ht)

theorem ncard_normSet (n : ℕ) : (normSet n).ncard = (quatsOfNorm n).card := by
  rw [normSet_eq_image, Set.ncard_image_of_injective _ ofTuple_injective, Set.ncard_coe_finset]

theorem finite_normSet (n : ℕ) : (normSet n).Finite := by
  rw [normSet_eq_image]; exact (Finset.finite_toSet _).image _

/-- There are exactly 8 units. -/
theorem ncard_units : (normSet 1).ncard = 8 := by
  rw [ncard_normSet]; decide +kernel

theorem mem_normSet_one (ε : ℍ[ℤ]) : ε ∈ normSet 1 ↔ normSq ε = 1 := by
  rw [mem_normSet]; simp

/-- Integer quaternions of norm `p ^ k` not divisible by `p`. -/
def primSet (p k : ℕ) : Set ℍ[ℤ] := {q | normSq q = (p : ℤ) ^ k ∧ red p q ≠ 0}

theorem mem_primSet (p k : ℕ) (q : ℍ[ℤ]) :
    q ∈ primSet p k ↔ normSq q = (p : ℤ) ^ k ∧ red p q ≠ 0 := Iff.rfl

theorem primSet_eq_image (p k : ℕ) :
    primSet p k = ofTuple '' (↑(primQuatsOfNorm (p : ℤ) (p ^ k)) : Set (ℤ × ℤ × ℤ × ℤ)) := by
  ext q
  rw [mem_primSet, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(q.re, q.imI, q.imJ, q.imK), ?_, rfl⟩
    rw [Finset.mem_coe, primQuatsOfNorm, Finset.mem_filter, mem_quatsOfNorm]
    refine ⟨?_, fun hd => h2 ((red_eq_zero_iff p q).mpr hd)⟩
    rw [← normSq_ofTuple]; push_cast; exact h1
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.mem_coe, primQuatsOfNorm, Finset.mem_filter, mem_quatsOfNorm] at ht
    refine ⟨?_, fun h0 => ht.2 ((red_eq_zero_iff p _).mp h0)⟩
    rw [normSq_ofTuple, ht.1]; push_cast; rfl

theorem ncard_primSet (p k : ℕ) :
    (primSet p k).ncard = (primQuatsOfNorm (p : ℤ) (p ^ k)).card := by
  rw [primSet_eq_image, Set.ncard_image_of_injective _ ofTuple_injective, Set.ncard_coe_finset]

theorem finite_primSet (p k : ℕ) : (primSet p k).Finite := by
  rw [primSet_eq_image]; exact (Finset.finite_toSet _).image _

/-- For norm `p`, the condition `q ≢ 0 (mod p)` is automatic. -/
theorem primSet_one (p : ℕ) (hp : p.Prime) : primSet p 1 = normSet p := by
  ext q
  rw [mem_primSet, mem_normSet, pow_one]
  refine ⟨fun h => h.1, fun h => ⟨h, fun h0 => ?_⟩⟩
  rw [red_eq_zero_iff] at h0
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h0
  rw [Quaternion.normSq_def', ha, hb, hc, hd] at h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = 1 := by
    apply mul_left_cancel₀ hp0
    linear_combination h
  have h2 : (p : ℤ) ∣ 1 := ⟨_, h1.symm⟩
  have h3 : p ∣ 1 := by exact_mod_cast h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-! ### The step `p ^ k → p ^ (k + 1)` -/

/-- **Step.** `#(norm p) * #A_k = 8 * #A_{k+1} + 8 * #A_k` for `k ≥ 1`: every pair `(π, r)`
either multiplies to a primitive quaternion of norm `p ^ (k+1)` (each hit by exactly 8 pairs)
or backtracks (exactly 8 choices of `π` for each `r`). -/
theorem primSet_step (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) :
    (normSet p).ncard * (primSet p k).ncard =
      8 * (primSet p (k + 1)).ncard + 8 * (primSet p k).ncard := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have unit_cancel : ∀ ε : ℍ[ℤ], normSq ε = 1 → ∀ y : ℍ[ℤ], ε * (star ε * y) = y := by
    intro ε hε y
    rw [← mul_assoc, Quaternion.self_mul_star, hε, Quaternion.coe_one, one_mul]
  have unit_cancel' : ∀ ε : ℍ[ℤ], normSq ε = 1 → ∀ y : ℍ[ℤ], star ε * (ε * y) = y := by
    intro ε hε y
    rw [← mul_assoc, Quaternion.star_mul_self, hε, Quaternion.coe_one, one_mul]
  -- the backtracking factor of each `r`
  have hback : ∀ r ∈ primSet p k, ∃ π₀ : ℍ[ℤ], normSq π₀ = (p : ℤ) ∧ ∀ π : ℍ[ℤ],
      normSq π = (p : ℤ) → (red p (π * r) = 0 ↔ ∃ ε : ℍ[ℤ], normSq ε = 1 ∧ π = ε * π₀) := by
    rintro r ⟨hr1, hr2⟩
    exact backtrack_orbit p hp hp2 r (by rw [hr1]; exact dvd_pow_self _ (by omega))
      (fun hd => hr2 ((red_eq_zero_iff p r).mpr hd))
  choose! π₀ hπ₀ hπ₀' using hback
  -- a factorisation of each `q` of norm `p ^ (k+1)`
  have hfac : ∀ q ∈ primSet p (k + 1), ∃ ρ σ : ℍ[ℤ], normSq ρ = (p : ℤ) ∧ q = ρ * σ := by
    rintro q ⟨hq1, hq2⟩
    exact exists_prime_left_factor p hp q (by rw [hq1]; exact dvd_pow_self _ (by omega))
      (fun hd => hq2 ((red_eq_zero_iff p q).mpr hd))
  choose! ρ σ hρ hσ using hfac
  set X : Set (ℍ[ℤ] × ℍ[ℤ]) :=
    {x | x.1 ∈ normSet p ∧ x.2 ∈ primSet p k ∧ red p (x.1 * x.2) ≠ 0} with hX
  set Bad : Set (ℍ[ℤ] × ℍ[ℤ]) :=
    {x | x.1 ∈ normSet p ∧ x.2 ∈ primSet p k ∧ red p (x.1 * x.2) = 0} with hBad
  have hunion : normSet p ×ˢ primSet p k = X ∪ Bad := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : red p (x.1 * x.2) = 0
      · exact Or.inr ⟨h1, h2, h⟩
      · exact Or.inl ⟨h1, h2, h⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2⟩
  have hfin : (normSet p ×ˢ primSet p k).Finite := (finite_normSet p).prod (finite_primSet p k)
  have hXfin : X.Finite := hfin.subset (by rw [hunion]; exact Set.subset_union_left)
  have hBfin : Bad.Finite := hfin.subset (by rw [hunion]; exact Set.subset_union_right)
  have hdisj : Disjoint X Bad := by
    rw [Set.disjoint_left]
    rintro x ⟨-, -, h⟩ ⟨-, -, h'⟩
    exact h h'
  -- count the bad pairs
  have hBadimg : Bad = (fun y : ℍ[ℤ] × ℍ[ℤ] => (y.1 * π₀ y.2, y.2)) '' (normSet 1 ×ˢ primSet p k) := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨ε, hε, he⟩ := (hπ₀' x.2 h2 x.1 h1).mp h3
      exact ⟨(ε, x.2), ⟨(mem_normSet_one ε).mpr hε, h2⟩, by show (ε * π₀ x.2, x.2) = x; rw [← he]⟩
    · rintro ⟨⟨ε, r⟩, ⟨hε, hr⟩, rfl⟩
      have hε' := (mem_normSet_one ε).mp hε
      have hn : normSq (ε * π₀ r) = (p : ℤ) := by rw [map_mul, hε', one_mul, hπ₀ r hr]
      exact ⟨hn, hr, (hπ₀' r hr _ hn).mpr ⟨ε, hε', rfl⟩⟩
  have hBadinj : Set.InjOn (fun y : ℍ[ℤ] × ℍ[ℤ] => (y.1 * π₀ y.2, y.2))
      (normSet 1 ×ˢ primSet p k) := by
    rintro ⟨ε, r⟩ ⟨hε, hr⟩ ⟨ε', r'⟩ ⟨hε', hr'⟩ h
    have e2 : r = r' := congrArg Prod.snd h
    subst e2
    have e1 : ε * π₀ r = ε' * π₀ r := congrArg Prod.fst h
    have hne : π₀ r ≠ 0 := by
      intro h0
      have := hπ₀ r hr
      rw [h0, map_zero] at this
      exact hp0 this.symm
    rw [mul_right_cancel₀ hne e1]
  have hBadcard : Bad.ncard = 8 * (primSet p k).ncard := by
    rw [hBadimg, (Set.ncard_image_iff ((finite_normSet 1).prod (finite_primSet p k))).mpr hBadinj,
      Set.ncard_prod, ncard_units]
  -- count the good pairs
  have hσ_mem : ∀ q ∈ primSet p (k + 1), ∀ ε : ℍ[ℤ], normSq ε = 1 →
      (ρ q * ε, star ε * σ q) ∈ X := by
    rintro q hq ε hε
    have hq' := hq
    obtain ⟨hq1, hq2⟩ := hq'
    have hprod : ρ q * ε * (star ε * σ q) = q := by
      rw [mul_assoc, unit_cancel ε hε, ← hσ q hq]
    have hnσ : normSq (σ q) = (p : ℤ) ^ k := by
      have := congrArg normSq (hσ q hq)
      rw [hq1, map_mul, hρ q hq, pow_succ'] at this
      exact (mul_left_cancel₀ hp0 this).symm
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · show normSq (ρ q * ε) = (p : ℤ)
      rw [map_mul, hε, mul_one, hρ q hq]
    · show normSq (star ε * σ q) = (p : ℤ) ^ k
      rw [map_mul, Quaternion.normSq_star, hε, one_mul, hnσ]
    · intro h0
      apply hq2
      rw [← hprod, red_mul, h0, mul_zero]
    · show red p (ρ q * ε * (star ε * σ q)) ≠ 0
      rw [hprod]; exact hq2
  have hXimg : X = (fun y : ℍ[ℤ] × ℍ[ℤ] => (ρ y.2 * y.1, star y.1 * σ y.2)) ''
      (normSet 1 ×ˢ primSet p (k + 1)) := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨π, r⟩ := x
      have h1' : normSq π = (p : ℤ) := h1
      have hq : π * r ∈ primSet p (k + 1) := by
        refine ⟨?_, h3⟩
        rw [map_mul, h1', h2.1, pow_succ']
      obtain ⟨ε, hε, he⟩ := left_prime_factor_unique p hp hp2 (π * r) (ρ (π * r)) π
        (σ (π * r)) r (hρ _ hq) h1' (hσ _ hq) rfl
        (fun hd => h3 ((red_eq_zero_iff p _).mpr hd))
      have hρ0 : ρ (π * r) ≠ 0 := by
        intro h0
        have := hρ _ hq
        rw [h0, map_zero] at this
        exact hp0 this.symm
      have hσr : σ (π * r) = ε * r := by
        apply mul_left_cancel₀ hρ0
        rw [← hσ _ hq, ← mul_assoc, ← he]
      refine ⟨(ε, π * r), ⟨(mem_normSet_one ε).mpr hε, hq⟩, ?_⟩
      show (ρ (π * r) * ε, star ε * σ (π * r)) = (π, r)
      rw [← he, hσr, unit_cancel' ε hε]
    · rintro ⟨⟨ε, q⟩, ⟨hε, hq⟩, rfl⟩
      exact hσ_mem q hq ε ((mem_normSet_one ε).mp hε)
  have hXinj : Set.InjOn (fun y : ℍ[ℤ] × ℍ[ℤ] => (ρ y.2 * y.1, star y.1 * σ y.2))
      (normSet 1 ×ˢ primSet p (k + 1)) := by
    rintro ⟨ε, q⟩ ⟨hε, hq⟩ ⟨ε', q'⟩ ⟨hε', hq'⟩ h
    have hε1 := (mem_normSet_one ε).mp hε
    have hε1' := (mem_normSet_one ε').mp hε'
    have e1 : ρ q * ε = ρ q' * ε' := congrArg Prod.fst h
    have e2 : star ε * σ q = star ε' * σ q' := congrArg Prod.snd h
    have hqq : q = q' := by
      calc q = ρ q * ε * (star ε * σ q) := by
            rw [mul_assoc, unit_cancel ε hε1, ← hσ q hq]
        _ = ρ q' * ε' * (star ε' * σ q') := by rw [e1, e2]
        _ = q' := by rw [mul_assoc, unit_cancel ε' hε1', ← hσ q' hq']
    subst hqq
    have hρ0 : ρ q ≠ 0 := by
      intro h0
      have := hρ q hq
      rw [h0, map_zero] at this
      exact hp0 this.symm
    rw [mul_left_cancel₀ hρ0 e1]
  have hXcard : X.ncard = 8 * (primSet p (k + 1)).ncard := by
    rw [hXimg, (Set.ncard_image_iff ((finite_normSet 1).prod (finite_primSet p (k + 1)))).mpr hXinj,
      Set.ncard_prod, ncard_units]
  calc (normSet p).ncard * (primSet p k).ncard = (normSet p ×ˢ primSet p k).ncard := by
        rw [Set.ncard_prod]
    _ = (X ∪ Bad).ncard := by rw [hunion]
    _ = X.ncard + Bad.ncard := Set.ncard_union_eq hdisj hXfin hBfin
    _ = _ := by rw [hXcard, hBadcard]

/-! ### Point count of the quadric `x₀² + x₁² + x₂² + x₃² = 0` over `ZMod p` -/

section Quadric

variable (p : ℕ) [Fact p.Prime]

instance : Finite ℍ[ZMod p] := Finite.of_equiv _ (QuaternionAlgebra.equivProd _ _ _).symm

theorem natCard_quat_zmod : Nat.card ℍ[ZMod p] = p * (p * (p * p)) := by
  rw [Nat.card_congr (QuaternionAlgebra.equivProd (-1 : ZMod p) 0 (-1)), Nat.card_prod,
    Nat.card_prod, Nat.card_prod, Nat.card_zmod]

/-- Number of `v` with `u * v = c`. -/
theorem sum_mul_eq (u c : ZMod p) :
    (∑ v : ZMod p, if u * v = c then 1 else 0) = if u = 0 then (if c = 0 then p else 0) else 1 := by
  by_cases hu : u = 0
  · subst hu
    by_cases hc : c = 0
    · subst hc; simp [ZMod.card]
    · simp [hc, Ne.symm hc]
  · simp only [hu, ite_false]
    have h : ∀ v : ZMod p, (u * v = c) ↔ v = c / u := by
      intro v
      constructor
      · intro h; rw [← h]; field_simp
      · intro h; rw [h]; field_simp
    simp [h]

theorem sum_ite_zero (X Y : ℕ) :
    (∑ u : ZMod p, if u = 0 then X else Y) + Y = X + p * Y := by
  have h1 : ∀ u : ZMod p, (if u = 0 then X else Y) + (if u = 0 then Y else 0) =
      (if u = 0 then X else 0) + Y := by
    intro u; split_ifs <;> ring
  have h2 := congrArg (fun f : ZMod p → ℕ => ∑ u, f u) (funext h1)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at h2
  exact h2

/-- The number of solutions of `u * v = w * z` over `ZMod p` is `p³ + p² - p`. -/
theorem card_hyperbolic :
    (Finset.univ.filter (fun y : (ZMod p × ZMod p × ZMod p) × ZMod p =>
      y.1.1 * y.2 = y.1.2.1 * y.1.2.2)).card + p = p ^ 3 + p ^ 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [sum_mul_eq]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have key : ∀ u : ZMod p,
      (∑ w : ZMod p, ∑ z : ZMod p, if u = 0 then (if w * z = 0 then p else 0) else 1) =
      if u = 0 then (∑ w : ZMod p, ∑ z : ZMod p, if w * z = 0 then p else 0) else p * p := by
    intro u
    split_ifs <;> simp [ZMod.card]
  simp only [key]
  have hX : (∑ w : ZMod p, ∑ z : ZMod p, if w * z = 0 then p else 0) + p = p * p + p * p := by
    have h1 : ∀ w : ZMod p, (∑ z : ZMod p, if w * z = 0 then p else 0) =
        if w = 0 then p * p else p := by
      intro w
      have := sum_mul_eq p w 0
      have h2 : (∑ z : ZMod p, if w * z = 0 then p else 0) =
          p * ∑ z : ZMod p, if w * z = 0 then 1 else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; split_ifs <;> simp
      rw [h2, this]
      by_cases hw : w = 0 <;> simp [hw]
    simp only [h1]
    exact sum_ite_zero p (p * p) p
  have hT := sum_ite_zero p (∑ w : ZMod p, ∑ z : ZMod p, if w * z = 0 then p else 0) (p * p)
  have e3 : p ^ 3 = p * (p * p) := by ring
  have e2 : p ^ 2 = p * p := by ring
  rw [e3, e2]
  linarith

/-- The quadric `N(x) = 0` in `ℍ[ZMod p]` has `p³ + p² - p` points (`p` odd). -/
theorem ncard_normSq_eq_zero (hp2 : p ≠ 2) :
    {x : ℍ[ZMod p] | normSq x = 0}.ncard + p = p ^ 3 + p ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨a₀, b₀, k₀, -, -, hk⟩ := Int.exists_sq_add_sq_add_one_eq_mul p
  have hst : ((a₀ : ZMod p)) ^ 2 + (b₀ : ZMod p) ^ 2 = -1 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hk
    push_cast at this
    rw [ZMod.natCast_self, mul_zero] at this
    linear_combination this
  generalize (a₀ : ZMod p) = s at hst
  generalize (b₀ : ZMod p) = t at hst
  let θ : ℍ[ZMod p] → (ZMod p × ZMod p × ZMod p) × ZMod p := fun x =>
    ((x.re - (s * x.imJ - t * x.imK), (s * x.imK + t * x.imJ) - x.imI,
      (s * x.imK + t * x.imJ) + x.imI), x.re + (s * x.imJ - t * x.imK))
  have hθ : ∀ x, θ x = ((x.re - (s * x.imJ - t * x.imK), (s * x.imK + t * x.imJ) - x.imI,
      (s * x.imK + t * x.imJ) + x.imI), x.re + (s * x.imJ - t * x.imK)) := fun x => rfl
  have hinj : Function.Injective θ := by
    intro x y h
    rw [hθ, hθ] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨eu, ew, ez⟩, ev⟩ := h
    have ea : x.re = y.re := mul_left_cancel₀ h2 (by linear_combination eu + ev)
    have E1 : s * x.imJ - t * x.imK = s * y.imJ - t * y.imK :=
      mul_left_cancel₀ h2 (by linear_combination ev - eu)
    have E2 : s * x.imK + t * x.imJ = s * y.imK + t * y.imJ :=
      mul_left_cancel₀ h2 (by linear_combination ew + ez)
    have eb : x.imI = y.imI := mul_left_cancel₀ h2 (by linear_combination ez - ew)
    have ec : x.imJ = y.imJ := by
      linear_combination (-s) * E1 - t * E2 + (x.imJ - y.imJ) * hst
    have ed : x.imK = y.imK := by
      linear_combination t * E1 - s * E2 + (x.imK - y.imK) * hst
    exact Quaternion.ext _ _ ea eb ec ed
  have hbij : Function.Bijective θ := by
    apply hinj.bijective_of_nat_card_le
    rw [natCard_quat_zmod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    apply le_of_eq; ring
  have hN : ∀ x : ℍ[ZMod p], normSq x = 0 ↔
      (θ x).1.1 * (θ x).2 = (θ x).1.2.1 * (θ x).1.2.2 := by
    intro x
    rw [hθ, Quaternion.normSq_def', ← sub_eq_zero (b := _ * _)]
    have : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 =
        (x.re - (s * x.imJ - t * x.imK)) * (x.re + (s * x.imJ - t * x.imK)) -
        ((s * x.imK + t * x.imJ) - x.imI) * ((s * x.imK + t * x.imJ) + x.imI) := by
      linear_combination (x.imJ ^ 2 + x.imK ^ 2) * hst
    rw [this]
  have himg : θ '' {x : ℍ[ZMod p] | normSq x = 0} =
      ↑(Finset.univ.filter (fun y : (ZMod p × ZMod p × ZMod p) × ZMod p =>
        y.1.1 * y.2 = y.1.2.1 * y.1.2.2)) := by
    ext y
    rw [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Finset.mem_univ _, (hN x).mp hx⟩
    · rintro ⟨-, hy⟩
      obtain ⟨x, rfl⟩ := hbij.2 y
      exact ⟨x, (hN x).mpr hy, rfl⟩
  rw [← Set.ncard_image_of_injective _ hinj, himg, Set.ncard_coe_finset]
  exact card_hyperbolic p

end Quadric

/-! ### The right ideal `{x : conj Q * x = 0}` is a plane `Q * (F + F e)` -/

section Param

variable {F : Type*} [Field F]

private theorem helper_I (Q y : ℍ[F]) (hD : Q.re ^ 2 + Q.imI ^ 2 ≠ 0) (h : star Q * y = 0)
    (h0 : y.re = 0) (h1 : y.imI = 0) : y = 0 := by
  have e1 : (star Q * y).imJ = 0 := by rw [h]; rfl
  have e2 : (star Q * y).imK = 0 := by rw [h]; rfl
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, h0, h1] at e1 e2
  have y2 : y.imJ = 0 := by
    have : (Q.re ^ 2 + Q.imI ^ 2) * y.imJ = 0 := by linear_combination Q.re * e1 - Q.imI * e2
    exact (mul_eq_zero.mp this).resolve_left hD
  have y3 : y.imK = 0 := by
    have : (Q.re ^ 2 + Q.imI ^ 2) * y.imK = 0 := by linear_combination Q.imI * e1 + Q.re * e2
    exact (mul_eq_zero.mp this).resolve_left hD
  exact Quaternion.ext _ _ h0 h1 y2 y3

private theorem helper_J (Q y : ℍ[F]) (hD : Q.re ^ 2 + Q.imJ ^ 2 ≠ 0) (h : star Q * y = 0)
    (h0 : y.re = 0) (h1 : y.imJ = 0) : y = 0 := by
  have e1 : (star Q * y).imI = 0 := by rw [h]; rfl
  have e2 : (star Q * y).imK = 0 := by rw [h]; rfl
  simp only [Quaternion.imI_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, h0, h1] at e1 e2
  have y1 : y.imI = 0 := by
    have : (Q.re ^ 2 + Q.imJ ^ 2) * y.imI = 0 := by linear_combination Q.re * e1 + Q.imJ * e2
    exact (mul_eq_zero.mp this).resolve_left hD
  have y3 : y.imK = 0 := by
    have : (Q.re ^ 2 + Q.imJ ^ 2) * y.imK = 0 := by linear_combination Q.re * e2 - Q.imJ * e1
    exact (mul_eq_zero.mp this).resolve_left hD
  exact Quaternion.ext _ _ h0 y1 h1 y3

private theorem helper_K (Q y : ℍ[F]) (hD : Q.re ^ 2 + Q.imK ^ 2 ≠ 0) (h : star Q * y = 0)
    (h0 : y.re = 0) (h1 : y.imK = 0) : y = 0 := by
  have e1 : (star Q * y).imI = 0 := by rw [h]; rfl
  have e2 : (star Q * y).imJ = 0 := by rw [h]; rfl
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, h0, h1] at e1 e2
  have y1 : y.imI = 0 := by
    have : (Q.re ^ 2 + Q.imK ^ 2) * y.imI = 0 := by linear_combination Q.re * e1 - Q.imK * e2
    exact (mul_eq_zero.mp this).resolve_left hD
  have y2 : y.imJ = 0 := by
    have : (Q.re ^ 2 + Q.imK ^ 2) * y.imJ = 0 := by linear_combination Q.imK * e1 + Q.re * e2
    exact (mul_eq_zero.mp this).resolve_left hD
  exact Quaternion.ext _ _ h0 y1 y2 h1

/-- For `Q ≠ 0` of norm `0` (characteristic `≠ 2`), the set `{x : conj Q * x = 0}` is
parametrised injectively by `F × F`. -/
theorem exists_param (h2 : (2 : F) ≠ 0) (Q : ℍ[F]) (hQ0 : Q ≠ 0) (hN : normSq Q = 0) :
    ∃ φ : F × F → ℍ[F], Function.Injective φ ∧ φ 0 = 0 ∧
      ∀ x, star Q * x = 0 ↔ ∃ t, φ t = x := by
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
  rcases hcase with hD | hD | hD
  · refine ⟨fun t => Q * ⟨t.1, t.2, 0, 0⟩, ?_, ?_, ?_⟩
    · intro t t' h
      have hr : (Q * (⟨t.1, t.2, 0, 0⟩ : ℍ[F])).re = (Q * (⟨t'.1, t'.2, 0, 0⟩ : ℍ[F])).re :=
        congrArg (fun z => z.re) h
      have he : (Q * (⟨t.1, t.2, 0, 0⟩ : ℍ[F])).imI = (Q * (⟨t'.1, t'.2, 0, 0⟩ : ℍ[F])).imI :=
        congrArg (fun z => z.imI) h
      simp only [Quaternion.re_mul, Quaternion.imI_mul] at hr he
      have e0 : t.1 = t'.1 := by
        have : (Q.re ^ 2 + Q.imI ^ 2) * (t.1 - t'.1) = 0 := by linear_combination Q.re * hr + Q.imI * he
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hD)
      have e1 : t.2 = t'.2 := by
        have : (Q.re ^ 2 + Q.imI ^ 2) * (t.2 - t'.2) = 0 := by linear_combination Q.re * he - Q.imI * hr
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hD)
      exact Prod.ext e0 e1
    · ext <;> simp
    · intro x
      constructor
      · intro hx
        refine ⟨((Q.re * x.re + Q.imI * x.imI) / (Q.re ^ 2 + Q.imI ^ 2), (-Q.imI * x.re + Q.re * x.imI) / (Q.re ^ 2 + Q.imI ^ 2)), ?_⟩
        obtain ⟨T, hT, r0, r1, r2, r3⟩ : ∃ T : ℍ[F], T = ⟨(Q.re * x.re + Q.imI * x.imI) / (Q.re ^ 2 + Q.imI ^ 2), (-Q.imI * x.re + Q.re * x.imI) / (Q.re ^ 2 + Q.imI ^ 2), 0, 0⟩ ∧
            T.re = (Q.re * x.re + Q.imI * x.imI) / (Q.re ^ 2 + Q.imI ^ 2) ∧ T.imI = (-Q.imI * x.re + Q.re * x.imI) / (Q.re ^ 2 + Q.imI ^ 2) ∧
            T.imJ = 0 ∧ T.imK = 0 :=
          ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        change Q * ⟨(Q.re * x.re + Q.imI * x.imI) / (Q.re ^ 2 + Q.imI ^ 2), (-Q.imI * x.re + Q.re * x.imI) / (Q.re ^ 2 + Q.imI ^ 2), 0, 0⟩ = x
        rw [← hT]
        have hy : star Q * (x - Q * T) = 0 := by
          rw [mul_sub, hx, ← mul_assoc, hstar, zero_mul, sub_zero]
        have h0 : (x - Q * T).re = 0 := by
          simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, r0, r1, r2, r3]
          field_simp
          ring
        have h1 : (x - Q * T).imI = 0 := by
          simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, r0, r1, r2, r3]
          field_simp
          ring
        exact (sub_eq_zero.mp (helper_I Q _ hD hy h0 h1)).symm
      · rintro ⟨t, rfl⟩
        change star Q * (Q * _) = 0
        rw [← mul_assoc, hstar, zero_mul]
  · refine ⟨fun t => Q * ⟨t.1, 0, t.2, 0⟩, ?_, ?_, ?_⟩
    · intro t t' h
      have hr : (Q * (⟨t.1, 0, t.2, 0⟩ : ℍ[F])).re = (Q * (⟨t'.1, 0, t'.2, 0⟩ : ℍ[F])).re :=
        congrArg (fun z => z.re) h
      have he : (Q * (⟨t.1, 0, t.2, 0⟩ : ℍ[F])).imJ = (Q * (⟨t'.1, 0, t'.2, 0⟩ : ℍ[F])).imJ :=
        congrArg (fun z => z.imJ) h
      simp only [Quaternion.re_mul, Quaternion.imJ_mul] at hr he
      have e0 : t.1 = t'.1 := by
        have : (Q.re ^ 2 + Q.imJ ^ 2) * (t.1 - t'.1) = 0 := by linear_combination Q.re * hr + Q.imJ * he
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hD)
      have e1 : t.2 = t'.2 := by
        have : (Q.re ^ 2 + Q.imJ ^ 2) * (t.2 - t'.2) = 0 := by linear_combination Q.re * he - Q.imJ * hr
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hD)
      exact Prod.ext e0 e1
    · ext <;> simp
    · intro x
      constructor
      · intro hx
        refine ⟨((Q.re * x.re + Q.imJ * x.imJ) / (Q.re ^ 2 + Q.imJ ^ 2), (-Q.imJ * x.re + Q.re * x.imJ) / (Q.re ^ 2 + Q.imJ ^ 2)), ?_⟩
        obtain ⟨T, hT, r0, r1, r2, r3⟩ : ∃ T : ℍ[F], T = ⟨(Q.re * x.re + Q.imJ * x.imJ) / (Q.re ^ 2 + Q.imJ ^ 2), 0, (-Q.imJ * x.re + Q.re * x.imJ) / (Q.re ^ 2 + Q.imJ ^ 2), 0⟩ ∧
            T.re = (Q.re * x.re + Q.imJ * x.imJ) / (Q.re ^ 2 + Q.imJ ^ 2) ∧ T.imJ = (-Q.imJ * x.re + Q.re * x.imJ) / (Q.re ^ 2 + Q.imJ ^ 2) ∧
            T.imI = 0 ∧ T.imK = 0 :=
          ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        change Q * ⟨(Q.re * x.re + Q.imJ * x.imJ) / (Q.re ^ 2 + Q.imJ ^ 2), 0, (-Q.imJ * x.re + Q.re * x.imJ) / (Q.re ^ 2 + Q.imJ ^ 2), 0⟩ = x
        rw [← hT]
        have hy : star Q * (x - Q * T) = 0 := by
          rw [mul_sub, hx, ← mul_assoc, hstar, zero_mul, sub_zero]
        have h0 : (x - Q * T).re = 0 := by
          simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, r0, r1, r2, r3]
          field_simp
          ring
        have h1 : (x - Q * T).imJ = 0 := by
          simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, r0, r1, r2, r3]
          field_simp
          ring
        exact (sub_eq_zero.mp (helper_J Q _ hD hy h0 h1)).symm
      · rintro ⟨t, rfl⟩
        change star Q * (Q * _) = 0
        rw [← mul_assoc, hstar, zero_mul]
  · refine ⟨fun t => Q * ⟨t.1, 0, 0, t.2⟩, ?_, ?_, ?_⟩
    · intro t t' h
      have hr : (Q * (⟨t.1, 0, 0, t.2⟩ : ℍ[F])).re = (Q * (⟨t'.1, 0, 0, t'.2⟩ : ℍ[F])).re :=
        congrArg (fun z => z.re) h
      have he : (Q * (⟨t.1, 0, 0, t.2⟩ : ℍ[F])).imK = (Q * (⟨t'.1, 0, 0, t'.2⟩ : ℍ[F])).imK :=
        congrArg (fun z => z.imK) h
      simp only [Quaternion.re_mul, Quaternion.imK_mul] at hr he
      have e0 : t.1 = t'.1 := by
        have : (Q.re ^ 2 + Q.imK ^ 2) * (t.1 - t'.1) = 0 := by linear_combination Q.re * hr + Q.imK * he
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hD)
      have e1 : t.2 = t'.2 := by
        have : (Q.re ^ 2 + Q.imK ^ 2) * (t.2 - t'.2) = 0 := by linear_combination Q.re * he - Q.imK * hr
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hD)
      exact Prod.ext e0 e1
    · ext <;> simp
    · intro x
      constructor
      · intro hx
        refine ⟨((Q.re * x.re + Q.imK * x.imK) / (Q.re ^ 2 + Q.imK ^ 2), (-Q.imK * x.re + Q.re * x.imK) / (Q.re ^ 2 + Q.imK ^ 2)), ?_⟩
        obtain ⟨T, hT, r0, r1, r2, r3⟩ : ∃ T : ℍ[F], T = ⟨(Q.re * x.re + Q.imK * x.imK) / (Q.re ^ 2 + Q.imK ^ 2), 0, 0, (-Q.imK * x.re + Q.re * x.imK) / (Q.re ^ 2 + Q.imK ^ 2)⟩ ∧
            T.re = (Q.re * x.re + Q.imK * x.imK) / (Q.re ^ 2 + Q.imK ^ 2) ∧ T.imK = (-Q.imK * x.re + Q.re * x.imK) / (Q.re ^ 2 + Q.imK ^ 2) ∧
            T.imI = 0 ∧ T.imJ = 0 :=
          ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        change Q * ⟨(Q.re * x.re + Q.imK * x.imK) / (Q.re ^ 2 + Q.imK ^ 2), 0, 0, (-Q.imK * x.re + Q.re * x.imK) / (Q.re ^ 2 + Q.imK ^ 2)⟩ = x
        rw [← hT]
        have hy : star Q * (x - Q * T) = 0 := by
          rw [mul_sub, hx, ← mul_assoc, hstar, zero_mul, sub_zero]
        have h0 : (x - Q * T).re = 0 := by
          simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, r0, r1, r2, r3]
          field_simp
          ring
        have h1 : (x - Q * T).imK = 0 := by
          simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, r0, r1, r2, r3]
          field_simp
          ring
        exact (sub_eq_zero.mp (helper_K Q _ hD hy h0 h1)).symm
      · rintro ⟨t, rfl⟩
        change star Q * (Q * _) = 0
        rw [← mul_assoc, hstar, zero_mul]

end Param

/-! ### The base case: `8 (p + 1)` quaternions of norm `p` -/

theorem red_surjective (p : ℕ) (x : ℍ[ZMod p]) : ∃ q : ℍ[ℤ], red p q = x := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.re
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective x.imI
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective x.imJ
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective x.imK
  exact ⟨⟨a, b, c, d⟩, Quaternion.ext _ _ ha hb hc hd⟩

/-- **Base case.** For an odd prime `p` there are exactly `8 (p + 1)` integer quaternions of
norm `p` (Jacobi's four-square theorem for primes). -/
theorem ncard_normSet_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (normSet p).ncard = 8 * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have hred_ne : ∀ π ∈ normSet p, red p π ≠ 0 := by
    intro π hπ
    rw [← primSet_one p hp] at hπ
    exact hπ.2
  have hred_norm : ∀ π ∈ normSet p, normSq (red p π) = 0 := by
    intro π hπ
    rw [normSq_red, (mem_normSet p π).mp hπ]; simp
  -- parametrisations of the ideals
  have hpar : ∀ π ∈ normSet p, ∃ φ : ZMod p × ZMod p → ℍ[ZMod p], Function.Injective φ ∧
      φ 0 = 0 ∧ ∀ x, star (red p π) * x = 0 ↔ ∃ t, φ t = x :=
    fun π hπ => exists_param h2 (red p π) (hred_ne π hπ) (hred_norm π hπ)
  choose! φ hφinj hφ0 hφ using hpar
  set Z : Set ℍ[ZMod p] := {x | x ≠ 0 ∧ normSq x = 0} with hZdef
  -- a prime above each isotropic vector
  have hlift : ∀ x ∈ Z, ∃ π : ℍ[ℤ], normSq π = (p : ℤ) ∧ star (red p π) * x = 0 := by
    rintro x ⟨hx0, hxN⟩
    obtain ⟨q, rfl⟩ := red_surjective p x
    have hdvd : (p : ℤ) ∣ normSq q := by
      rw [normSq_red] at hxN
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxN
    obtain ⟨π, h1, h2'⟩ := peel_aux p hp hp2 q hdvd hx0
    exact ⟨π, h1, by rw [← red_star, ← red_mul]; exact h2'⟩
  choose! ϖ hϖ hϖ' using hlift
  set W : Set (ℍ[ℤ] × ℍ[ZMod p]) :=
    {w | w.1 ∈ normSet p ∧ w.2 ≠ 0 ∧ star (red p w.1) * w.2 = 0} with hWdef
  -- first count
  have hW1 : W = (fun y : ℍ[ℤ] × (ZMod p × ZMod p) => (y.1, φ y.1 y.2)) ''
      (normSet p ×ˢ {t : ZMod p × ZMod p | t ≠ 0}) := by
    ext w
    constructor
    · rintro ⟨h1, h2', h3⟩
      obtain ⟨t, ht⟩ := (hφ w.1 h1 w.2).mp h3
      refine ⟨(w.1, t), ⟨h1, ?_⟩, ?_⟩
      · intro t0
        apply h2'
        rw [← ht, show t = 0 from t0, hφ0 w.1 h1]
      · show (w.1, φ w.1 t) = w
        rw [ht]
    · rintro ⟨⟨π, t⟩, ⟨hπ, ht⟩, rfl⟩
      refine ⟨hπ, ?_, (hφ π hπ _).mpr ⟨t, rfl⟩⟩
      intro h0
      apply ht
      apply hφinj π hπ
      show φ π t = φ π 0
      rw [hφ0 π hπ]; exact h0
  have hinj1 : Set.InjOn (fun y : ℍ[ℤ] × (ZMod p × ZMod p) => (y.1, φ y.1 y.2))
      (normSet p ×ˢ {t : ZMod p × ZMod p | t ≠ 0}) := by
    rintro ⟨π, t⟩ ⟨hπ, ht⟩ ⟨π', t'⟩ ⟨hπ', ht'⟩ h
    have e1 : π = π' := congrArg Prod.fst h
    subst e1
    have e2 : φ π t = φ π t' := congrArg Prod.snd h
    rw [hφinj π hπ e2]
  have hm : {t : ZMod p × ZMod p | t ≠ 0}.ncard + 1 = p * p := by
    have h := Set.ncard_add_ncard_compl ({0} : Set (ZMod p × ZMod p))
    rw [Set.ncard_singleton, Nat.card_prod, Nat.card_zmod] at h
    have e : ({0} : Set (ZMod p × ZMod p))ᶜ = {t : ZMod p × ZMod p | t ≠ 0} := by
      ext t; simp
    rw [e] at h
    omega
  have hWc1 : W.ncard = (normSet p).ncard * {t : ZMod p × ZMod p | t ≠ 0}.ncard := by
    rw [hW1, (Set.ncard_image_iff ((finite_normSet p).prod (Set.toFinite _))).mpr hinj1,
      Set.ncard_prod]
  -- second count
  have hW2 : W = (fun y : ℍ[ℤ] × ℍ[ZMod p] => (ϖ y.2 * y.1, y.2)) '' (normSet 1 ×ˢ Z) := by
    ext w
    constructor
    · rintro ⟨h1, h2', h3⟩
      obtain ⟨π, x⟩ := w
      have h1' : normSq π = (p : ℤ) := h1
      have hxN : normSq x = 0 := by
        by_contra hne
        apply hred_ne π h1
        apply eq_zero_of_star_mul_eq_zero x (red p π) hne
        have := congrArg star h3
        rw [star_mul, star_star, star_zero] at this
        exact this
      have hxZ : x ∈ Z := ⟨h2', hxN⟩
      obtain ⟨q, hq⟩ := red_surjective p x
      have hqne : ¬ ((p : ℤ) ∣ q.re ∧ (p : ℤ) ∣ q.imI ∧ (p : ℤ) ∣ q.imJ ∧ (p : ℤ) ∣ q.imK) := by
        intro hd
        apply h2'
        rw [← hq]; exact (red_eq_zero_iff p q).mpr hd
      obtain ⟨r, hr⟩ := exists_eq_mul_of_red p hp.ne_zero π q h1'
        (by rw [red_mul, red_star, hq]; exact h3)
      obtain ⟨r', hr'⟩ := exists_eq_mul_of_red p hp.ne_zero (ϖ x) q (hϖ x hxZ)
        (by rw [red_mul, red_star, hq]; exact hϖ' x hxZ)
      obtain ⟨ε, hε, he⟩ := left_prime_factor_unique p hp hp2 q (ϖ x) π r' r (hϖ x hxZ) h1'
        hr' hr hqne
      refine ⟨(ε, x), ⟨(mem_normSet_one ε).mpr hε, hxZ⟩, ?_⟩
      show (ϖ x * ε, x) = (π, x)
      rw [← he]
    · rintro ⟨⟨ε, x⟩, ⟨hε, hx⟩, rfl⟩
      have hε' := (mem_normSet_one ε).mp hε
      refine ⟨?_, hx.1, ?_⟩
      · show normSq (ϖ x * ε) = (p : ℤ)
        rw [map_mul, hε', mul_one, hϖ x hx]
      · show star (red p (ϖ x * ε)) * x = 0
        rw [red_mul, star_mul, mul_assoc, hϖ' x hx, mul_zero]
  have hinj2 : Set.InjOn (fun y : ℍ[ℤ] × ℍ[ZMod p] => (ϖ y.2 * y.1, y.2)) (normSet 1 ×ˢ Z) := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩ ⟨ε', x'⟩ ⟨hε', hx'⟩ h
    have e2 : x = x' := congrArg Prod.snd h
    subst e2
    have e1 : ϖ x * ε = ϖ x * ε' := congrArg Prod.fst h
    have hne : ϖ x ≠ 0 := by
      intro h0
      have := hϖ x hx
      rw [h0, map_zero] at this
      exact hp0 this.symm
    rw [mul_left_cancel₀ hne e1]
  have hWc2 : W.ncard = 8 * Z.ncard := by
    rw [hW2, (Set.ncard_image_iff ((finite_normSet 1).prod (Set.toFinite _))).mpr hinj2,
      Set.ncard_prod, ncard_units]
  -- the quadric
  have hZc : Z.ncard + 1 + p = p ^ 3 + p ^ 2 := by
    have h := ncard_normSq_eq_zero p hp2
    have e : {x : ℍ[ZMod p] | normSq x = 0} = insert 0 Z := by
      ext x
      constructor
      · intro hx
        by_cases h0 : x = 0
        · exact Or.inl h0
        · exact Or.inr ⟨h0, hx⟩
      · rintro (rfl | ⟨-, hx⟩)
        · exact map_zero _
        · exact hx
    rw [e, Set.ncard_insert_of_notMem (fun h : (0 : ℍ[ZMod p]) ∈ Z => h.1 rfl) (Set.toFinite _)] at h
    exact h
  -- arithmetic
  generalize {t : ZMod p × ZMod p | t ≠ 0}.ncard = m at hm hWc1
  generalize Z.ncard = z at hWc2 hZc
  generalize (normSet p).ncard = n at hWc1 ⊢
  have e3 : p ^ 3 + p ^ 2 = p * (m + 1) + (m + 1) := by rw [hm]; ring
  have hz : z = (p + 1) * m := by
    have : z + 1 + p = p * m + p + m + 1 := by rw [hZc, e3]; ring
    linarith
  have hm0 : 0 < m := by
    have := hp.two_le
    nlinarith
  apply Nat.eq_of_mul_eq_mul_right hm0
  rw [← hWc1, hWc2, hz]; ring

/-! ### The general count -/

/-- `#{q : N(q) = p ^ (j+1), q ≢ 0 (mod p)} = 8 (p + 1) p ^ j`. -/
theorem ncard_primSet_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    (primSet p (j + 1)).ncard = 8 * (p + 1) * p ^ j := by
  induction j with
  | zero => rw [zero_add, primSet_one p hp, ncard_normSet_prime p hp hp2]; simp
  | succ j ih =>
    have h := primSet_step p hp hp2 (j + 1) (by omega)
    rw [ncard_normSet_prime p hp hp2, ih] at h
    have : 8 * (primSet p (j + 1 + 1)).ncard = 8 * (8 * (p + 1) * p ^ (j + 1)) := by
      rw [pow_succ]; linarith
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

/-- For norm `p ^ (j+1)`, primitive means not divisible by `p`. -/
theorem primitive_iff_of_normSq_prime_pow (p : ℕ) (hp : p.Prime) (j : ℕ) (q : ℍ[ℤ])
    (hq : normSq q = (p : ℤ) ^ (j + 1)) : Primitive q ↔ red p q ≠ 0 := by
  constructor
  · intro h h0
    exact h p hp ((red_eq_zero_iff p q).mp h0)
  · intro h ℓ hℓ hd
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd'⟩⟩ := hd
    have h1 : ((ℓ : ℕ) : ℤ) ∣ ((p ^ (j + 1) : ℕ) : ℤ) := by
      push_cast
      rw [← hq, Quaternion.normSq_def', ha, hb, hc, hd']
      exact ⟨ℓ * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2), by ring⟩
    have h2 : ℓ ∣ p ^ (j + 1) := by exact_mod_cast h1
    have h3 : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h2)
    subst h3
    exact h ((red_eq_zero_iff ℓ q).mpr ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd'⟩⟩)

/-- **P3 (general count), set form.** For an odd prime `p` and `k = j + 1 ≥ 1`, there are exactly
`8 (p + 1) p ^ (k - 1)` primitive integer quaternions of norm `p ^ k`. -/
theorem ncard_primitive_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    {q : ℍ[ℤ] | Primitive q ∧ normSq q = (p : ℤ) ^ (j + 1)}.ncard = 8 * (p + 1) * p ^ j := by
  have e : {q : ℍ[ℤ] | Primitive q ∧ normSq q = (p : ℤ) ^ (j + 1)} = primSet p (j + 1) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (primitive_iff_of_normSq_prime_pow p hp j q h2).mp h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(primitive_iff_of_normSq_prime_pow p hp j q h1).mpr h2, h1⟩
  rw [e, ncard_primSet_prime_pow p hp hp2 j]

/-- **P3 (general count), tuple form.** The Finset of integer 4-tuples of norm `p ^ (j+1)` not
all divisible by `p` has `8 (p + 1) p ^ j` elements. -/
theorem card_primQuatsOfNorm_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    (primQuatsOfNorm (p : ℤ) (p ^ (j + 1))).card = 8 * (p + 1) * p ^ j := by
  rw [← ncard_primSet, ncard_primSet_prime_pow p hp hp2 j]

/-- Jacobi's four-square count for an odd prime, tuple form: `r₄(p) = 8 (p + 1)`. -/
theorem card_quatsOfNorm_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (quatsOfNorm p).card = 8 * (p + 1) := by
  rw [← ncard_normSet, ncard_normSet_prime p hp hp2]

end PrimeRotations
