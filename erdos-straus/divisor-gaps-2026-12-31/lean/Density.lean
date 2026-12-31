import DensityResidue
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Squarefree density in the equality progression with an explicit uniform remainder. -/
open Finset ArithmeticFunction
namespace Density

private theorem sq_dvd {d a b : ℕ} (ap : 0<a) (sf : Squarefree b) :
    d^2 ∣ a^2*b ↔ d ∣ a := by
  constructor
  · intro h
    obtain ⟨x,y,co,dx,ay⟩ := Nat.exists_coprime d a
    have gp : 0<Nat.gcd d a := Nat.gcd_pos_of_pos_right _ ap
    let g := Nat.gcd d a
    change d=x*g at dx
    change a=y*g at ay
    rw [dx,ay,mul_pow,mul_pow,mul_comm (x^2),mul_comm (y^2),mul_assoc] at h
    have dd := (co.pow 2 2).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (pow_pos gp 2) h)
    have one := Nat.isUnit_iff.mp (sf x (by rwa [← sq]))
    rw [dx,one,one_mul]
    exact Nat.gcd_dvd_right _ _
  · exact fun h => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _

private theorem indicator (n Y : ℕ) (np : 0<n) (ny : n≤Y) :
    (∑ d ∈ (range (Y.sqrt+1)).filter (fun d => d^2 ∣ n), (moebius d : ℝ)) =
      if Squarefree n then 1 else 0 := by
  obtain ⟨a,b,e,sf⟩ := exists_sq_mul_squarefree n
  have ap : 0<a := by
    by_contra! h
    simp [show a=0 by omega] at e
    omega
  have eq : (range (Y.sqrt+1)).filter (fun d => d^2 ∣ n) = a.divisors := by
    ext d
    rw [mem_filter,mem_range,Nat.mem_divisors,← e,sq_dvd ap sf]
    constructor
    · exact fun h => ⟨h.2,ap.ne'⟩
    · intro h
      have dn : d^2 ∣ n := by rw [← e,sq_dvd ap sf]; exact h.1
      have le := (Nat.le_of_dvd np dn).trans ny
      rw [sq] at le
      exact ⟨Nat.lt_succ_of_le (Nat.le_sqrt.mpr le),h.1⟩
  have iff : Squarefree n ↔ a=1 := by
    constructor
    · intro hn
      exact Nat.isUnit_iff.mp (hn a ⟨b,by rw [← sq,e]⟩)
    · intro ha
      simpa [← e,ha] using sf
  rw [eq,← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simp [iff]

private theorem invert (Y : ℕ) :
    (((range (Y+1)).filter (fun n => n%84=17 ∧ Squarefree n)).card : ℝ) =
      ∑ d ∈ range (Y.sqrt+1), (moebius d : ℝ) *
        (((range (Y+1)).filter (fun n => n%84=17 ∧ d^2 ∣ n)).card : ℝ) := by
  simp_rw [← filter_filter,← sum_boole]
  rw [show (∑ d ∈ range (Y.sqrt+1), (moebius d : ℝ) *
      ∑ n ∈ (range (Y+1)).filter (fun n => n%84=17), if d^2 ∣ n then (1:ℝ) else 0) =
    ∑ n ∈ (range (Y+1)).filter (fun n => n%84=17),
      ∑ d ∈ range (Y.sqrt+1), (if d^2 ∣ n then (moebius d : ℝ) else 0) by
        simp_rw [mul_sum,mul_ite,mul_one,mul_zero]
        rw [sum_comm]]
  refine sum_congr rfl ?_
  intro n hn
  rw [← sum_filter, indicator n Y]
  · have h := (mem_filter.mp hn).2; omega
  · have h := mem_range.mp (mem_filter.mp hn).1; omega

private noncomputable def term (d : ℕ) : ℝ :=
  if Nat.Coprime d 84 then (moebius d : ℝ) / (d:ℝ)^2 else 0

private theorem mu_le (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=d))

private theorem term_le (d : ℕ) : ‖term d‖ ≤ 1 / (d:ℝ)^2 := by
  unfold term
  split
  · rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
    exact div_le_div_of_nonneg_right (mu_le d) (sq_nonneg _)
  · rw [norm_zero]; positivity

private theorem summ : Summable (fun d => ‖term d‖) :=
  Summable.of_nonneg_of_le (fun d => norm_nonneg _) term_le
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

private theorem tail (k : ℕ) (kp : 0<k) :
    |∑' i : ℕ, term (i+k)| ≤ 2 / (k:ℝ) := by
  have s := (summable_nat_add_iff k).mpr summ
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm s).trans (s.tsum_le_of_sum_range_le ?_)
  intro n
  let f (i : ℕ) : ℝ := -(2/((i+k:ℕ) : ℝ))
  calc
    _ ≤ ∑ i ∈ range n, (f (i+1)-f i) := by
      refine sum_le_sum (fun i _ => (term_le _).trans ?_)
      unfold f
      rw [show i+1+k=i+k+1 by omega,Nat.cast_add (i+k) 1,Nat.cast_one]
      have h : (1:ℝ) ≤ (↑(i+k):ℝ) := by exact_mod_cast (show 1 ≤ i + k by omega)
      have p : (0:ℝ) < (↑(i+k):ℝ) := by linarith
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_range_sub]
      unfold f
      rw [zero_add]
      linarith [show (0:ℝ) ≤ 2/((n+k:ℕ):ℝ) by positivity]

private theorem localError (Y d : ℕ) :
    |(moebius d : ℝ) *
        (((range (Y+1)).filter (fun n => n%84=17 ∧ d^2 ∣ n)).card : ℝ) -
        (Y:ℝ)/84 * term d| ≤ 1 := by
  unfold term
  split
  next co =>
    have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at co)
    rw [show (Y:ℝ)/84 * ((moebius d : ℝ)/(d:ℝ)^2) =
        (moebius d : ℝ) * ((Y:ℝ)/(84*d^2)) by ring,← mul_sub,abs_mul]
    simpa using mul_le_mul (mu_le d) (residue Y d dp co) (abs_nonneg _) zero_le_one
  next bad =>
    have empty : (range (Y+1)).filter (fun n => n%84=17 ∧ d^2 ∣ n) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro n hn
      obtain ⟨_,modn,dn⟩ := mem_filter.mp hn
      have co : Nat.Coprime n 84 := by
        rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,modn]
        decide
      exact bad (co.of_dvd_left ((dvd_pow_self d (by decide : 2 ≠ 0)).trans dn))
    simp [empty]

theorem estimate (Y : ℕ) :
    |(((Finset.range (Y+1)).filter (fun n => n%84=17 ∧ Squarefree n)).card : ℝ) -
      (Y:ℝ) /84 * (∑' d : ℕ, if Nat.Coprime d 84 then (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)^2 else 0)|
      ≤ 2*((Nat.sqrt Y : ℝ)+1) := by
  let k := Y.sqrt+1
  have kp : 0<k := by unfold k; omega
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have ky : (Y:ℝ)<(k:ℝ)*k := by
    exact_mod_cast (Nat.sqrt_lt.mp (show Y.sqrt < k by unfold k; omega))
  have hs : |(Y:ℝ)/84 * ∑' i : ℕ, term (i+k)| ≤ (k:ℝ) := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤Y/84 by positivity)]
    refine (mul_le_mul_of_nonneg_left (tail k kp) (by positivity : (0:ℝ)≤Y/84)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ kr]
    linarith [Nat.cast_nonneg (α:=ℝ) Y]
  rw [invert,show (∑' d : ℕ, if Nat.Coprime d 84 then (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)^2 else 0)
       = (∑ d ∈ range k, term d) + ∑' i : ℕ, term (i+k) from
          (summ.of_norm.sum_add_tsum_nat_add k).symm,
      mul_add, ← sub_sub]
  refine (abs_sub _ _).trans ?_
  rw [show 2*((Nat.sqrt Y:ℝ)+1) = (k:ℝ) + k by unfold k; push_cast; ring]
  refine add_le_add ?_ hs
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=range k) (fun d _ => localError Y d)).trans ?_
  simp

#print axioms estimate
end Density
