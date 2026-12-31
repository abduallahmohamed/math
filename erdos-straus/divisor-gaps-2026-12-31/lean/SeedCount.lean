import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
namespace SeedCount
abbrev Seed := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def Valid (C : ℕ) (x : Seed) : Prop :=
  let (t,u,w,k,a,b) := x
  0<t*u*w ∧ t*u*w ≤30*C ∧ k*a*b=t*w^2+4

private theorem prod_rpow (s : Finset ℕ) (e : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ s, ((p:ℝ)^δ)^e p) = (↑(∏ p ∈ s, p^e p):ℝ)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    rw [prod_insert h, prod_insert h, ih, Nat.cast_mul, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul_natCast (by positivity), mul_comm δ, Real.rpow_natCast_mul (by positivity)]

/-- Uniform subpower divisor estimate. Bernoulli handles the finitely many
small primes with a common constant, independently of their valuations. -/
theorem divisor_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℝ, 0<D ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ) ≤ D*(n:ℝ)^δ := by
  let q : ℝ := 2^δ
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hd
  let r := q-1
  have hr : 0 < r := by unfold r; linarith
  let L := 1 + r⁻¹
  have hL : 1 ≤ L := le_add_of_nonneg_right (inv_nonneg.mpr hr.le)
  let N := ⌈(2:ℝ)^δ⁻¹⌉₊
  let f (p : ℕ) := if p<N then L else 1
  have single (p e : ℕ) (hp : 2 ≤ p) : (e:ℝ)+1 ≤ f p * ((p:ℝ)^δ)^e := by
    unfold f
    split
    · have a : (1:ℝ) + e*r ≤ ((p:ℝ)^δ)^e := by
        apply (one_add_mul_le_pow (by linarith : -2 ≤ r) e).trans
        rw [show 1+r=q by unfold r; ring]
        exact pow_le_pow_left₀ (by linarith) (Real.rpow_le_rpow (by norm_num)
          (by exact_mod_cast hp) hd.le) e
      refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ L))
      unfold L
      have ri := mul_inv_cancel₀ hr.ne'
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) hr.le,
        inv_pos.mpr hr, congrArg ((e:ℝ)*·) ri]
    · rename_i hn
      rw [one_mul]
      have p0 : (2:ℝ)^δ⁻¹ ≤ (p:ℝ) := Nat.ceil_le.mp (not_lt.mp hn)
      have p1 := Real.rpow_le_rpow (by positivity) p0 hd.le
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hd.ne', Real.rpow_one] at p1
      have tiny : (e:ℝ)+1 ≤ (2:ℝ)^e := by
        exact_mod_cast (show e+1 ≤ 2^e from Nat.lt_two_pow_self)
      exact tiny.trans (pow_le_pow_left₀ (by norm_num) p1 e)
  refine ⟨L^N,pow_pos (by linarith) _,?_⟩
  intro n hn
  have ff : ∏ p ∈ n.primeFactors, f p ≤ L^N := by
    unfold f
    rw [prod_ite (fun _ => L) (fun _ => 1), prod_const_one, mul_one, prod_const]
    apply pow_le_pow_right₀ hL
    apply le_trans (b:= (range N).card)
    · exact card_le_card (fun p h => mem_range.mpr (mem_filter.mp h).2)
    · exact (card_range N).le
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, f p * ((p:ℝ)^δ)^n.factorization p := by
      apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      intro p hp
      rw [Nat.cast_add,Nat.cast_one]
      exact single p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_rpow _ (fun p => n.factorization p),
        ← Nat.prod_primeFactors_pow_factorization hn.ne']
      exact mul_le_mul_of_nonneg_right ff (by positivity)

private theorem fibre {α β : Type} {S : Finset α} {T : Finset β}
    [DecidableEq β] {f : α → β} (maps : ∀ x ∈ S, f x ∈ T)
    {A B : ℝ} (small : (T.card:ℝ) ≤ A) (bp : 0≤B)
    (h : ∀ b ∈ T, ((S.filter (fun a => f a = b)).card:ℝ) ≤ B) :
    (S.card:ℝ) ≤ A*B := by
  rw [card_eq_sum_card_fiberwise (f:=f) (s:=S) (t:=T) maps,Nat.cast_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right small bp

private def total : Seed → ℕ := fun (t,u,w,_,_,_) => t*u*w
private def left : Seed → ℕ × ℕ := fun (t,u,_,_,_,_) => (t,u)
private def right : Seed → ℕ × ℕ := fun (_,_,_,_,a,b) => (a,b)
private def target : Seed → ℕ := fun (t,_,w,_,_,_) => t*w^2+4

private theorem target_bound {C : ℕ} (hc : 0<C) {x : Seed} (h : Valid C x) :
    0 < target x ∧ target x ≤ 904*C^2 := by
  obtain ⟨t,u,w,k,a,b⟩ := x
  obtain ⟨hp,hs,_⟩ := h
  have tw : t*w ≤ t*u*w := by
    have up := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hp)
    exact Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ up)
  have wp : w ≤ t*u*w := Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hp)
  have eq : t*w^2 = (t*w)*w := by ring
  change 0<t*w^2+4 ∧ t*w^2+4≤904*C^2
  rw [eq]
  exact ⟨by omega, by nlinarith [Nat.mul_le_mul (tw.trans hs) (wp.trans hs)]⟩

private theorem unique_w {x y : Seed} (xp : 0 < total x) (et : total x = total y)
    (el : left x = left y) : x.2.2.1 = y.2.2.1 := by
  obtain ⟨t,u,w,k,a,b⟩ := x
  obtain ⟨t',u',w',k',a',b'⟩ := y
  simp only [left, Prod.mk.injEq] at el
  obtain ⟨rfl,rfl⟩ := el
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right xp : 0<t*u) et

private theorem same_target {x y : Seed} (xp : 0 < total x) (et : total x = total y)
    (el : left x = left y) : target x = target y := by
  have ew := unique_w xp et el
  change x.1*x.2.2.1^2+4=y.1*y.2.2.1^2+4
  rw [ew, show x.1=y.1 from congrArg (fun p : ℕ × ℕ => p.1) el]

private theorem unique_seed {C : ℕ} {x y : Seed} (hx : Valid C x) (hy : Valid C y)
    (et : total x = total y) (el : left x = left y) (er : right x = right y) : x=y := by
  have ew := unique_w hx.1 et el
  obtain ⟨t,u,w,k,a,b⟩ := x
  obtain ⟨t',u',w',k',a',b'⟩ := y
  simp only [left, right, Prod.mk.injEq] at el er
  obtain ⟨rfl,rfl⟩ := el
  obtain ⟨rfl,rfl⟩ := er
  change w=w' at ew
  subst w'
  have e : k*(a*b)=k'*(a*b) := by rw [← mul_assoc,← mul_assoc,hx.2.2,hy.2.2]
  have hp : 0<k*(a*b) := by rw [← mul_assoc,hx.2.2]; omega
  rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hp) e]

private theorem count_of_uniform {C : ℕ} (hc : 0<C)
    {H : ℝ} (hh : 0≤H) (h : ∀ n : ℕ, 0<n → n ≤ 904*C^2 →
      ((n.divisors ×ˢ n.divisors).card:ℝ) ≤ H)
    (S : Finset Seed) (hs : ∀ x ∈ S, Valid C x) :
    (S.card:ℝ) ≤ (30*C:ℝ)*(H*H) := by
  have maps : ∀ x ∈ S, total x ∈ Icc 1 (30*C) := fun x hx =>
    mem_Icc.mpr ⟨(hs x hx).1,(hs x hx).2.1⟩
  apply fibre maps (by simp) (mul_nonneg hh hh)
  intro n hn
  obtain ⟨hnp,hns⟩ := mem_Icc.mp hn
  have nn : n ≠ 0 := by omega
  have hcn : n ≤ 904*C^2 := by nlinarith
  let T := S.filter (fun a => total a=n)
  have lefts : ∀ x ∈ T, left x ∈ n.divisors ×ˢ n.divisors := by
    rintro ⟨t,u,w,k,a,b⟩ hx
    have et : t*u*w=n := (mem_filter.mp hx).2
    apply mem_product.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨⟨u*w,by dsimp [left]; rw [← et]; ring⟩,nn⟩,
           Nat.mem_divisors.mpr ⟨⟨t*w,by dsimp [left]; rw [← et]; ring⟩,nn⟩⟩
  apply fibre lefts (h n hnp hcn) hh
  intro z _
  let U := T.filter (fun a => left a=z)
  have facts : ∀ x ∈ U, Valid C x ∧ total x=n ∧ left x=z := by
    intro x hx
    obtain ⟨ht,hl⟩ := mem_filter.mp hx
    obtain ⟨hS,hN⟩ := mem_filter.mp ht
    exact ⟨hs x hS,hN,hl⟩
  rcases U.eq_empty_or_nonempty with hempty|⟨x,hx⟩
  · change (U.card:ℝ) ≤ H
    rw [hempty,card_empty,Nat.cast_zero]
    exact hh
  have xf := facts x hx
  have rights : Set.MapsTo right ↑U ↑((target x).divisors ×ˢ (target x).divisors) := by
    intro y hy
    have yf := facts y hy
    rw [same_target xf.1.1 (xf.2.1.trans yf.2.1.symm) (xf.2.2.trans yf.2.2.symm)]
    obtain ⟨t,u,w,k,a,b⟩ := y
    have eq : k*a*b=t*w^2+4 := yf.1.2.2
    have nz : t*w^2+4 ≠ 0 := by omega
    apply mem_product.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨⟨k*b,by dsimp [target,right]; rw [← eq]; ring⟩,nz⟩,
           Nat.mem_divisors.mpr ⟨⟨k*a,by dsimp [target,right]; rw [← eq]; ring⟩,nz⟩⟩
  have inj : Set.InjOn right ↑U := by
    intro v hv w hw ev
    have a := facts v hv
    have b := facts w hw
    exact unique_seed a.1 b.1 (a.2.1.trans b.2.1.symm) (a.2.2.trans b.2.2.symm) ev
  have ht := target_bound hc xf.1
  exact le_trans (Nat.cast_le.mpr (card_le_card_of_injOn right rights inj)) (h _ ht.1 ht.2)

/-- For a fixed total t*u*w the first two variables are divisors of that total.
The last two variables divide t*w²+4. These four choices determine the seed.
All four divisors come from numbers at most 904*C². -/
theorem bound {ε : ℝ} (he : 0<ε) :
    ∃ A : ℝ, 0<A ∧ ∀ C : ℕ, 0<C → ∀ S : Finset Seed,
      (∀ x ∈ S, Valid C x) → (S.card:ℝ) ≤ A*(C:ℝ)^(1+ε) := by
  let δ := ε/8
  have hd : 0<δ := by unfold δ; positivity
  obtain ⟨D,hD,divisor⟩ := divisor_bound hd
  refine ⟨30 * (D * (904:ℝ)^δ)^4, by positivity, ?_⟩
  intro C hc S hs
  let R := D * (904*(C:ℝ)^2)^δ
  have uniform (n : ℕ) (hn : 0<n) (hnc : n≤904*C^2) :
      ((n.divisors ×ˢ n.divisors).card:ℝ) ≤ R^2 := by
    have dn : (n.divisors.card:ℝ) ≤ R :=
      (divisor n hn).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnc) hd.le) hD.le)
    rw [card_product, Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (by positivity) dn 2
  refine le_trans (count_of_uniform hc (sq_nonneg R) uniform S hs) (le_of_eq ?_)
  have cp : 0<(C:ℝ) := by positivity
  have e : (C:ℝ)^ε=(((C:ℝ)^2)^δ)^4 := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul cp.le]
    congr 1
    unfold δ
    norm_num
    ring
  unfold R
  rw [Real.rpow_add cp, Real.rpow_one,e,Real.mul_rpow (by norm_num) (by positivity)]
  ring

#print axioms divisor_bound
#print axioms bound
end SeedCount
