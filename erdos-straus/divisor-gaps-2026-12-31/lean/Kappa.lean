import IntegralGap
import Mathlib.Data.Nat.Squarefree

namespace IntegralGap

/-- Product of the odd primes appearing to odd multiplicity in D. -/
def kappa (D : ℕ) := ∏ p ∈ D.primeFactors with 2<p ∧ D.factorization p%2=1, p

variable {D K p : ℕ}

private theorem Kernel.parity (h : Kernel D K) (nd : D ≠ 0) (hp : 2 < p) :
    D.factorization p % 2 = K.factorization p := by
  obtain ⟨_,sf,u,eq⟩ := h
  have lim := sf.natFactorization_le_one p
  have nz : u≠0 := by intro e; simp [e] at eq; exact nd eq
  rcases eq with eq|eq
  · rw [eq,Nat.factorization_mul sf.ne_zero (pow_ne_zero _ nz),
        Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    omega
  · have small : Nat.factorization 2 p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    rw [eq,Nat.factorization_mul (mul_ne_zero (by decide) sf.ne_zero) (pow_ne_zero _ nz),
        Nat.factorization_pow,Nat.factorization_mul (by decide) sf.ne_zero,
        Finsupp.add_apply,Finsupp.add_apply,small,Finsupp.smul_apply,smul_eq_mul]
    omega

theorem Kernel.eq_kappa (h : Kernel D K) (nd : D ≠ 0) : K = kappa D := by
  have inputs : (D.primeFactors.filter (fun p => 2<p ∧ D.factorization p%2=1)) =
      K.primeFactors := by
    ext p
    rw [Finset.mem_filter,Nat.mem_primeFactors,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨pr,_,_⟩,hp,par⟩
      rw [h.parity nd hp] at par
      exact ⟨pr,Nat.dvd_of_factorization_pos (by omega),h.2.1.ne_zero⟩
    · rintro ⟨pr,dvd,_⟩
      have hp : 2<p := by
        have := pr.two_le
        have := h.1
        by_contra! bad
        rw [show p=2 by omega] at dvd
        omega
      have dvdD : K ∣ D := by
        obtain ⟨u,eq|eq⟩ := h.2.2
        · rw [eq]; exact dvd_mul_right _ _
        · rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact ⟨⟨pr,dvd_trans dvd dvdD,nd⟩,hp,
        (h.parity nd hp).trans (Nat.factorization_eq_one_of_squarefree h.2.1 pr dvd)⟩
  unfold kappa
  rw [inputs,Nat.prod_primeFactors_of_squarefree h.2.1]

theorem kernel_iff (nd : D ≠ 0) : Kernel D K ↔ K=kappa D := by
  refine ⟨fun h => h.eq_kappa nd,?_⟩
  intro e
  obtain ⟨u,h⟩ := existsKernel D
  rwa [e,← h.eq_kappa nd]

#print axioms kernel_iff

theorem kappa_mul_square (D A : ℕ) (nd : D ≠ 0) (na : A ≠ 0) :
    kappa (D*A^2) = kappa D := by
  refine ((kernel_iff (mul_ne_zero nd (pow_ne_zero _ na))).mp ?_).symm
  obtain ⟨o,sf,u,h⟩ := (kernel_iff nd).mpr (rfl : kappa D=kappa D)
  refine ⟨o,sf,u*A,?_⟩
  rw [mul_pow,← mul_assoc,← mul_assoc]
  rcases h with h|h
  · exact Or.inl (congrArg (·*A^2) h)
  · exact Or.inr (congrArg (·*A^2) h)

theorem kappa_intrinsic {n m z s y : ℕ} (np : 0<n) (mp : 0<m) (zp : 0<z)
    (cop : p.Coprime (n*m)) (line : 4*z=p*s+1)
    (nm : n*m=z*y) (add : n+m=y*s) :
    kappa y = kappa (Nat.gcd (Nat.gcd n m) (p*z)) := by
  obtain ⟨A,h⟩ := intrinsic np mp zp cop line nm add
  have yp : y≠0 := by intro e; rw [e,mul_zero] at nm; exact (Nat.mul_pos np mp).ne' nm
  rw [h] at yp ⊢
  exact kappa_mul_square _ _ (left_ne_zero_of_mul yp)
    (fun e => yp (by rw [e]; simp))

#print axioms kappa_intrinsic
end IntegralGap
