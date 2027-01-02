import ValleyMain
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
open scoped NumberTheorySymbols
namespace Multiple.Valley

private theorem onlyFactors (q : ℕ) (hq : q.Prime) (h : q ∣ 360372507646466607889-1) :
    q=2 ∨ q=3 ∨ q=31151 ∨ q=206077 ∨ q=75167 ∨ q=15559 := by
  rw [show 360372507646466607889-1=2^4*3*31151*206077*75167*15559 by decide] at h
  simp only [hq.dvd_mul] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31151)).mp h
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 206077)).mp h
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 75167)).mp h
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 15559)).mp h
    omega

set_option maxHeartbeats 3500000 in
theorem primeSharp : Nat.Prime 360372507646466607889 := by
  apply lucas_primality _ 17
  · change (17 : ZMod 360372507646466607889) ^ 360372507646466607888 = 1
    reduce_mod_char
  intro q hq h
  rcases onlyFactors q hq h with rfl|rfl|rfl|rfl|rfl|rfl
  · change (17 : ZMod 360372507646466607889) ^ 180186253823233303944 ≠ 1
    reduce_mod_char
    decide
  · change (17 : ZMod 360372507646466607889) ^ 120124169215488869296 ≠ 1
    reduce_mod_char
    decide
  · change (17 : ZMod 360372507646466607889) ^ 11568569472776688 ≠ 1
    reduce_mod_char
    decide
  · change (17 : ZMod 360372507646466607889) ^ 1748727454526544 ≠ 1
    reduce_mod_char
    decide
  · change (17 : ZMod 360372507646466607889) ^ 4794291479591664 ≠ 1
    reduce_mod_char
    decide
  · change (17 : ZMod 360372507646466607889) ^ 23161675406290032 ≠ 1
    reduce_mod_char
    decide

set_option maxHeartbeats 2000000 in
theorem leastSharp : Offset.Least 360372507646466607889 17 := by
  refine ⟨by decide,by decide,by norm_num,?_⟩
  intro n np hn
  by_contra! h
  interval_cases n <;> norm_num at hn

theorem sharp :
    ∃ p n m z s R c v : ℕ, p.Prime ∧ p%840=289 ∧ p%24=1 ∧ Offset.Least p v ∧
      0<n ∧ 0<m ∧ 0<z ∧ n≤m ∧ ¬p ∣ n ∧ ¬p ∣ m ∧
      4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)) ∧
      4*z=p*s+1 ∧ R ∣ s ∧ 4*R+c=p ∧ v=17 ∧ c=13 ∧ 6*v=7*c+11 := by
  refine ⟨360372507646466607889,90863209897072743038,10630218892585308841273,
    56817400616988652272941770983421379871022,630651888381316563783,
    90093126911616651969,13,17,primeSharp,by decide,by decide,leastSharp,?_⟩
  decide +kernel

#check sharp
#print axioms primeSharp
#print axioms leastSharp
#print axioms sharp
end Multiple.Valley

