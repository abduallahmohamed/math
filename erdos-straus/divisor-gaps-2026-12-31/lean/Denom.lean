import Mertens
import Sieve
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Real Finset
namespace Denom

/-- The additive error in the available classes turns into a summable error
after reciprocation. -/
theorem reciprocal {x r A : ℝ} (hx : 1 ≤ x) (hr : 0 < r) (hA : 0 ≤ A)
    (hub : r ≤ x/2 + A*x^((3:ℝ)/4)) :
    2 * (log x / x) ≤ log x / r + 4*A*(log x / x^((5:ℝ)/4)) := by
  have xp : 0 < x := by linarith
  have lp := log_nonneg hx
  have prod : x ^ ((5:ℝ)/4) * x ^ ((3:ℝ)/4) = x^2 := by
    rw [← Real.rpow_add xp, show ((5:ℝ)/4 + 3/4) = 2 by norm_num]
    norm_num
  have ie : 1 / x^((5:ℝ)/4) = x^((3:ℝ)/4) / x^2 := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, mul_comm, prod]
  have d : 2 / x ≤ 1 / (x/2+A*x^((3:ℝ)/4)) + 4*A*x^((3:ℝ)/4) / x^2 := by
    have pos : 0 < x/2+A*x^((3:ℝ)/4) := by positivity
    field_simp
    nlinarith only [sq_nonneg (A*x^((3:ℝ)/4))]
  calc
    _ = log x * (2 / x) := by ring
    _ ≤ log x * (1 / r + 4*A*x^((3:ℝ)/4) / x^2) := by
      exact mul_le_mul_of_nonneg_left (d.trans
        (add_le_add_left (one_div_le_one_div_of_le hr hub) _)) lp
    _ = _ := by
      rw [show 4*A*x^((3:ℝ)/4) / x^2 = 4*A*(1 / x^((5:ℝ)/4)) by rw [ie]; ring]
      ring

/-- Cover all primes, spending a bounded extra coefficient on the
finitely many primes below the threshold. An empty set can be enlarged
by one residue to keep every reciprocal well defined. -/
theorem cover (T : ℕ) (S : Finset ℕ)
    (h : ∀ p:ℕ, Nat.Prime p → T≤p → ∃ R:Finset ℕ,
      (R.card:ℝ) ≤ (p:ℝ)/2+200*(p:ℝ)^((3:ℝ)/4) ∧ ∀ b∈S, p<b → b%p∈R) :
    ∃ R : ℕ → Finset ℕ, ∀ p, Nat.Prime p → 0 < ((R p).card:ℝ) ∧
      ((R p).card:ℝ) ≤ (p:ℝ)/2+(200+T)*(p:ℝ)^((3:ℝ)/4) ∧
      ∀ b∈S, p<b → b%p∈R p := by
  have per (p : ℕ) : ∃ R:Finset ℕ, p.Prime → 0 < (R.card:ℝ) ∧
      (R.card:ℝ) ≤ (p:ℝ)/2+(200+T)*(p:ℝ)^((3:ℝ)/4) ∧
      ∀ b∈S, p<b → b%p∈R := by
    by_cases hp : p.Prime
    · have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
      have hpow := Real.one_le_rpow (show 1 ≤ (p:ℝ) by linarith)
        (show 0 ≤ (3:ℝ)/4 by norm_num)
      by_cases ht : T ≤ p
      · obtain ⟨R,r,hR⟩ := h p hp ht
        rcases R.eq_empty_or_nonempty with e|e
        · refine ⟨{0},fun _ => ⟨by simp,?_,?_⟩⟩
          · simp only [card_singleton, Nat.cast_one]
            linarith [show (0:ℝ) ≤ (200+T)*(p:ℝ)^((3:ℝ)/4) by positivity]
          · intro b hb hl
            have := hR b hb hl
            simp [e] at this
        · exact ⟨R,fun _ => ⟨by exact_mod_cast card_pos.mpr e,
            r.trans (by nlinarith [show (0:ℝ) ≤ T*(p:ℝ)^((3:ℝ)/4) by positivity]),hR⟩⟩
      · refine ⟨range p,fun _ => ⟨?_,?_,fun b _ _ => mem_range.mpr (Nat.mod_lt b hp.pos)⟩⟩
        · rw [card_range]; linarith
        · rw [card_range]
          have : (p:ℝ) < T := by exact_mod_cast lt_of_not_ge ht
          nlinarith
    · exact ⟨∅, fun h' => (hp h').elim⟩
  choose R hR using per
  exact ⟨R,hR⟩

noncomputable def loss (p : ℕ) := log p / (p:ℝ)^((5:ℝ)/4)

theorem denominator (A : ℝ) (hA : 0 ≤ A) (R : ℕ → Finset ℕ)
    (hr : ∀ p : ℕ, p.Prime → 0 < ((R p).card:ℝ) ∧
      ((R p).card:ℝ) ≤ (p:ℝ)/2+A*(p:ℝ)^((3:ℝ)/4))
    (N : ℕ) :
    2 * (∑ p ∈ (range (N+1)).filter Nat.Prime, log p / (p:ℝ)) ≤
       (∑ p ∈ (range (N+1)).filter Nat.Prime, log p / ((R p).card:ℝ)) +
       4*A*∑' p, loss p := by
  let P := (range (N+1)).filter Nat.Prime
  have lpos (p : ℕ) : 0 ≤ loss p := by
    unfold loss
    rcases p.eq_zero_or_pos with h|h
    · simp [h]
    · exact div_nonneg (log_nonneg (by exact_mod_cast h)) (by positivity)
  have ls : Summable loss := Mertens.summable_log (by norm_num)
  have lt : ∑ p ∈ P, loss p ≤ ∑' p, loss p := ls.sum_le_tsum P (fun p _ => lpos p)
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left lt (by positivity : 0≤4*A)) _)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have prime := (mem_filter.mp hp).2
  exact reciprocal (by exact_mod_cast prime.one_lt.le) (hr p prime).1 hA (hr p prime).2

/-- Square-root sieve bound for a set restricted above each prime by
at most p/2 + 200 p^(3/4) residues. The constant depends only on T. -/
theorem bound (T : ℕ) : ∃ C:ℝ, 0<C ∧ ∀ B:ℝ, 1≤B → ∀ S:Finset ℕ,
    (∀ b∈S,0<b ∧ (b:ℝ)≤B) →
    (∀ p:ℕ, Nat.Prime p → T≤p → ∃ R:Finset ℕ,
      (R.card:ℝ) ≤ (p:ℝ)/2+200*(p:ℝ)^((3:ℝ)/4) ∧ ∀ b∈S, p<b → b%p∈R) →
    (S.card:ℝ) ≤ C*Real.sqrt B := by
  obtain ⟨c,hc⟩ := Mertens.lower
  let A : ℝ := 200+T
  let K : ℝ := 1+c+2*A*(∑' p, loss p)
  have pos : 0 < 1 + log 4 := by linarith [log_nonneg (show (1:ℝ)≤4 by norm_num)]
  refine ⟨(1+log 4)*(exp K+1),by positivity,?_⟩
  intro B hB S hb h
  obtain ⟨R,hR⟩ := cover T S h
  have bpos : 0 < B := by linarith
  have rt : 1 ≤ √B := by simpa using Real.sqrt_le_sqrt hB
  let N := ⌈exp K * √B⌉₊
  have nlo : exp K * √B ≤ N := Nat.le_ceil _
  have nhi : (N:ℝ) ≤ (exp K+1)*√B := by
    have hc' : (N:ℝ) < exp K * √B + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have np : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) nlo
  have logs := log_le_log (by positivity) nlo
  rw [log_mul (by positivity) (by positivity),log_exp,log_sqrt bpos.le] at logs
  let P := (range (N+1)).filter Nat.Prime
  have prime (p : ℕ) (hp : p∈P) : p.Prime := (mem_filter.mp hp).2
  have hq (p : ℕ) (hp : p∈P) : (p:ℝ) ≤ N := by
    exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
  have hd : 1 ≤ (∑ p ∈ P, log p / ((R p).card:ℝ)) - log B := by
    have de := denominator A (by unfold A; positivity) R
      (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩) N
    have m := hc N (by exact_mod_cast np)
    unfold K at logs
    unfold P
    linarith only [de,m,logs]
  refine (LargerSieve.siftedWithCutoff S P R B N hB np.le hb prime hq ?_ hd).trans ?_
  · intro p hp b hb' lt
    exact (hR p (prime p hp)).2.2 b hb' (by exact_mod_cast (hq p hp).trans_lt lt)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left nhi pos.le

#print axioms bound
end Denom
