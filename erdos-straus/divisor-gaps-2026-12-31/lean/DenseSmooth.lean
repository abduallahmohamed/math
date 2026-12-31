import Harmonic

/-! Positive density of smooth numbers at each fixed power, by counting
incidences with prime divisors in the interval (√Y, Y]. -/
namespace Linnik
open Finset
open scoped Classical

noncomputable def pool (Y N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => ∀ q : ℕ, q.Prime → q ∣ n → q ≤ Y

private theorem pool_mem {Y N n : ℕ} :
    n ∈ pool Y N ↔ 0 < n ∧ n ≤ N ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ Y := by
  simp only [pool,mem_filter,mem_Icc,and_assoc,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

private theorem pool_full {Y N : ℕ} (lt : N ≤ Y) : (pool Y N).card = N := by
  have eq : pool Y N = Icc 1 N := by
    ext n
    rw [pool_mem,mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,fun _ _ dv =>
      (Nat.le_of_dvd h.1 dv).trans (h.2.trans lt)⟩⟩
  rw [eq,Nat.card_Icc,Nat.add_sub_cancel]

private theorem pool_mul {p Y N : ℕ} (pp : p.Prime) (py : p ≤ Y) :
    (pool Y (N / p)).card ≤ ((pool Y N).filter (p ∣ ·)).card := by
  apply card_le_card_of_injOn (p * ·)
  · intro n hn
    obtain ⟨np,nl,s⟩ := pool_mem.mp hn
    refine mem_filter.mpr ⟨pool_mem.mpr ⟨Nat.mul_pos pp.pos np,
      (Nat.mul_le_mul_left p nl).trans (Nat.mul_div_le N p),?_⟩,dvd_mul_right _ _⟩
    intro q qp dv
    rcases qp.dvd_mul.mp dv with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq qp pp).mp h]; exact py
    exact s q qp h
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left pp.pos h

private theorem multiplicity {n Y k : ℕ} (P : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≤ Y ∧ Y < p^2) (hy : 1 < Y) (np : 0 < n)
    (bound : n^2 ≤ Y^k) : (P.filter (· ∣ n)).card ≤ k := by
  let T := P.filter (· ∣ n)
  have sub : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hm,dv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(pr p hm).1,dv,np.ne'⟩
  have low : ∏ p ∈ T, p ≤ n := Nat.le_of_dvd np
    ((prod_dvd_prod_of_subset T n.primeFactors id sub).trans (Nat.prod_primeFactors_dvd n))
  apply (Nat.pow_le_pow_iff_right hy).mp
  calc
    Y^T.card = ∏ _p ∈ T, Y := (prod_const _).symm
    _ ≤ ∏ p ∈ T, p^2 := prod_le_prod (fun p hp => (pr p (mem_filter.mp hp).1).2.2.le)
    _ = (∏ p ∈ T, p)^2 := Finset.prod_pow T 2 id
    _ ≤ n^2 := Nat.pow_le_pow_left low _
    _ ≤ Y^k := bound

private theorem incidences {N Y k : ℕ} (P : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≤ Y ∧ Y < p^2) (hy : 1 < Y)
    (bound : N^2 ≤ Y^k) :
    ∑ p ∈ P, (pool Y (N/p)).card ≤ k * (pool Y N).card := by
  calc
    _ ≤ ∑ p ∈ P, ((pool Y N).filter (p ∣ ·)).card :=
      sum_le_sum fun p hp => pool_mul (pr p hp).1 (pr p hp).2.1
    _ = ∑ n ∈ pool Y N, (P.filter (· ∣ n)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _n ∈ pool Y N, k := by
      apply sum_le_sum
      intro n hn
      obtain ⟨np,nl,_⟩ := pool_mem.mp hn
      exact multiplicity P pr hy np ((Nat.pow_le_pow_left nl 2).trans bound)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

private theorem lower_floor {N p : ℕ} (pp : 0 < p) (pn : p ≤ N) :
    (N:ℝ)*(1/(p:ℝ)) ≤ 2*((N / p : ℕ):ℝ) := by
  have pos : 1 ≤ N / p := (Nat.le_div_iff_mul_le pp).mpr (by simpa using pn)
  have e : N ≤ 2*(N/p)*p := by
    have h := Nat.lt_div_mul_add (a:=N) pp
    nlinarith [Nat.mul_le_mul_right p pos]
  rw [← mul_div_assoc,mul_one]
  exact (div_le_iff₀ (by exact_mod_cast pp : (0:ℝ)<p)).mpr (by exact_mod_cast e)

private theorem smaller {N Y k p : ℕ} (bound : N^2 ≤ Y^(k+1))
    (hy : 1 < Y) (sq : Y < p^2) :
    (N/p)^2 ≤ Y^k := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Y by omega)
  calc
    _ ≤ p^2*(N/p)^2 := Nat.mul_le_mul_right _ sq.le
    _ = (p*(N/p))^2 := (mul_pow _ _ _).symm
    _ ≤ N^2 := Nat.pow_le_pow_left (Nat.mul_div_le N p) _
    _ ≤ Y^(k+1) := bound
    _ = _ := pow_succ' _ _

private theorem density (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℕ, 1 < Y → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≤ Y ∧ Y < p^2) → (1:ℝ)/4 ≤ ∑ p ∈ P, 1/(p:ℝ) →
      ∀ N : ℕ, N^2 ≤ Y^k → (N:ℝ) ≤ C * ((pool Y N).card:ℝ) := by
  induction k with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro Y hy P _ _ N hN
    rw [pow_zero] at hN
    rw [pool_full (show N ≤ Y by nlinarith),one_mul]
  | succ k ih =>
    obtain ⟨C,hC,ih⟩ := ih
    have cp : 0 < C := by linarith
    have ul : 1 ≤ 8*C*((k:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    refine ⟨8*C*((k:ℝ)+1),ul,?_⟩
    intro Y hy P pr sumP N hN
    by_cases ny : N ≤ Y
    · rw [pool_full ny]
      exact le_mul_of_one_le_left (by positivity) ul
    have ini := incidences P pr hy hN
    have cast : ∑ p ∈ P, ((pool Y (N/p)).card:ℝ) ≤ ((k:ℝ)+1)*((pool Y N).card:ℝ) := by
      exact_mod_cast ini
    have est : (N:ℝ)*(1/4) ≤ (2*C)*(((k:ℝ)+1)*((pool Y N).card:ℝ)) := by
      calc
        _ ≤ (N:ℝ)*(∑ p ∈ P, 1/(p:ℝ)) := mul_le_mul_of_nonneg_left sumP (by positivity)
        _ = ∑ p ∈ P, (N:ℝ)*(1/(p:ℝ)) := mul_sum _ _ _
        _ ≤ ∑ p ∈ P, (2*C)*((pool Y (N/p)).card:ℝ) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨pp,py,sq⟩ := pr p hp
          rw [mul_assoc]
          exact (lower_floor pp.pos (py.trans (le_of_not_ge ny))).trans
            (mul_le_mul_of_nonneg_left (ih Y hy P pr sumP _ (smaller hN hy sq)) (by norm_num))
        _ = (2*C)*∑ p ∈ P, ((pool Y (N/p)).card:ℝ) := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left cast (by positivity)
    linarith

/-- A fixed positive proportion of [1, Y^k] has no prime factor above Y.
Only the exponent k affects the constants. -/
theorem denseSmooth (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ Y^k ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ Y) ∧
      (Y : ℝ)^k ≤ C * (S.card : ℝ) := by
  obtain ⟨C,cp,h⟩ := density (k*2)
  obtain ⟨Y₀,good⟩ := harmonic
  refine ⟨C,by linarith,Y₀+2,?_⟩
  intro Y yb
  obtain ⟨P,pr,sumP⟩ := good Y (by omega)
  refine ⟨pool Y (Y^k),fun _ hn => pool_mem.mp hn,?_⟩
  rw [← Nat.cast_pow]
  exact h Y (by omega) P pr sumP (Y^k) (pow_mul Y k 2).symm.le

#print axioms denseSmooth
end Linnik
