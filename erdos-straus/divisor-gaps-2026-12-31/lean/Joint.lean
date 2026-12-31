import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Joint
open Finset
variable {q : ℕ} [Fact q.Prime]

def Sol (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4*x*y*z = p*(x*y+x*z+y*z)

omit [Fact q.Prime] in
theorem split {p N a b : ℕ} (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q)
    (ha : a ∣ p*N) (hb : b ∣ p*N) (hs : q ∣ a+b) : Sol p := by
  have hab := Nat.mul_pos hp hN
  have h1 := Nat.pos_of_dvd_of_pos ha hab
  have h2 := Nat.pos_of_dvd_of_pos hb hab
  obtain ⟨y,hy⟩ := ha
  obtain ⟨z,hz⟩ := hb
  obtain ⟨k,hk⟩ := hs
  have py : 0 < y := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hy; omega)
  have pz : 0 < z := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hz; omega)
  have pk : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  refine ⟨N,y*k,z*k,hN,Nat.mul_pos py pk,Nat.mul_pos pz pk,?_⟩
  calc
    _ = (4*N)*y*z*k*k := by ring
    _ = p*(y*k*(z*k))+(q*k)*y*z*k := by rw [row]; ring
    _ = p*(y*k*(z*k))+(a*y)*z*k+(b*z)*y*k := by rw [← hk]; ring
    _ = _ := by rw [← hy,← hz]; ring

def step (a : ℕ) (S : Finset (ZMod q)) := S ∪ S.image ((a : ZMod q) * ·)
def supp (q : ℕ) [Fact q.Prime] : List ℕ → Finset (ZMod q)
  | [] => {1}
  | a :: L => step a (supp q L)

theorem represented {L : List ℕ} {x : ZMod q} (hx : x ∈ supp q L) :
    ∃ d : ℕ, d ∣ L.prod ∧ (d : ZMod q) = x := by
  induction L generalizing x with
  | nil => exact ⟨1,dvd_refl _,by simpa [supp] using (show x = 1 by simpa [supp] using hx).symm⟩
  | cons a L ih =>
    rw [supp,step,mem_union] at hx
    rw [List.prod_cons]
    rcases hx with hx | hx
    · obtain ⟨d,h,e⟩ := ih hx
      exact ⟨d,dvd_mul_of_dvd_right h a,e⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨d,h,rfl⟩ := ih hu
      exact ⟨a*d,Nat.mul_dvd_mul_left a h, Nat.cast_mul _ _⟩

def Miss (w : ZMod q) (S : Finset (ZMod q)) :=
  ∀ x ∈ S, -x ∉ S ∧ w*x ∉ S

theorem noSol {p N : ℕ} {L : List ℕ} (hp : 0 < p) (hN : 0 < N)
    (row : 4*N = p+q) (hL : L.prod ∣ N) (fail : ¬Sol p) :
    Miss (-(p : ZMod q)) (supp q L) := by
  intro x hx
  obtain ⟨d,hd,rfl⟩ := represented hx
  have hd' := hd.trans hL
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := represented h
    apply fail
    apply split hp hN row (dvd_mul_of_dvd_right (hb.trans hL) p)
      (dvd_mul_of_dvd_right hd' p)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,e,neg_add_cancel]
  · intro h
    obtain ⟨b,hb,e⟩ := represented h
    apply fail
    apply split hp hN row (dvd_mul_of_dvd_right (hb.trans hL) p)
      (Nat.mul_dvd_mul_left p hd')
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,e,neg_mul,neg_add_cancel]

def Active (w : ZMod q) (a : ℕ) :=
  ∃ k : ℕ, (a : ZMod q)^k = -1 ∨ (a : ZMod q)^k = w

theorem one_mem_supp (L : List ℕ) : (1 : ZMod q) ∈ supp q L := by
  induction L with
  | nil => simp [supp]
  | cons a L ih => exact mem_union_left _ ih

theorem shrink {w : ZMod q} {a : ℕ} {S : Finset (ZMod q)}
    (h : Miss w (step a S)) : Miss w S := by
  intro x hx
  have k := h x (mem_union_left _ hx)
  exact ⟨fun g => k.1 (mem_union_left _ g),fun g => k.2 (mem_union_left _ g)⟩

theorem gain {w : ZMod q} {a : ℕ} {S : Finset (ZMod q)}
    (one : 1 ∈ S) (h : Miss w (step a S)) (ha : Active w a) :
    S.card + 1 ≤ (step a S).card := by
  by_contra! bad
  have eq : S = step a S := eq_of_subset_of_card_le subset_union_left (by omega)
  have powers (i : ℕ) : (a : ZMod q)^i ∈ S := by
    induction i with
    | zero => simpa using one
    | succ i ih =>
      rw [pow_succ',eq]
      exact mem_union_right _ (mem_image_of_mem _ ih)
  obtain ⟨k,hk⟩ := ha
  have u := powers k
  have r := shrink h 1 one
  rw [mul_one] at r
  rcases hk with e|e
  · exact r.1 (e ▸ u)
  · exact r.2 (e ▸ u)

theorem growth {w : ZMod q} (L R : List ℕ)
    (h : Miss w (supp q (L ++ R))) (act : ∀ a ∈ L, Active w a) :
    (supp q R).card + L.length ≤ (supp q (L ++ R)).card ∧ Miss w (supp q R) := by
  induction L with
  | nil => exact ⟨by simp,h⟩
  | cons a L ih =>
    rw [List.cons_append,supp] at h ⊢
    obtain ⟨s,m⟩ := ih (shrink h) (fun b hb => act b (List.mem_cons_of_mem _ hb))
    have g := gain (one_mem_supp _) h (act a (by simp))
    exact ⟨by rw [List.length_cons]; omega,m⟩

theorem doubled {a m : ℕ} {E : List ℕ} (nz : (a : ZMod q) ≠ 0)
    (out : (a : ZMod q)^m ≠ 1) (inside : ∀ b ∈ E, (b : ZMod q)^m = 1) :
    (supp q (a :: E)).card = 2*(supp q E).card := by
  have closed : ∀ x ∈ supp q E, x^m = 1 := by
    clear out nz
    induction E with
    | nil => simp [supp]
    | cons b E ih =>
      have ih' := ih (fun c hc => inside c (List.mem_cons_of_mem _ hc))
      intro x hx
      rcases mem_union.mp hx with k|k
      · exact ih' x k
      obtain ⟨u,hu,rfl⟩ := mem_image.mp k
      rw [mul_pow,inside b (by simp),ih' u hu,one_mul]
  have dis : Disjoint (supp q E) ((supp q E).image ((a : ZMod q) * ·)) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have z := closed _ hx
    rw [mul_pow,closed y hy,mul_one] at z
    exact out z
  rw [supp,step,card_union_of_disjoint dis,
    card_image_of_injOn (fun _ _ _ _ h => mul_left_cancel₀ nz h),two_mul]

private theorem path (f : ℕ → ℕ) (h : ∀ i, f i + f (i+1) ≤ 1) (n : ℕ) :
    2 * (∑ i ∈ range n, f i) + f n ≤ n + f 0 := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    have := h i
    omega

theorem capacity {w : ZMod q} {S : Finset (ZMod q)} {t : ℕ}
    (h : Miss w S) (order : w^(2*t+1) = 1) :
    (2*t+1)*S.card ≤ (q-1)*t := by
  have nz : w ≠ 0 := by
    intro he
    simp [he,pow_succ] at order
  let U := (univ : Finset (ZMod q)).erase 0
  let T (i : ℕ) := S.image (w^i * ·)
  let f (x : ZMod q) (i : ℕ) : ℕ := if x ∈ T i then 1 else 0
  have size (i : ℕ) : ∑ x ∈ U, f x i = S.card := by
    have sub : T i ⊆ U := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have yn : y ≠ 0 := by
        intro e
        subst y
        exact (h 0 hy).1 (by simpa using hy)
      exact mem_erase.mpr ⟨mul_ne_zero (pow_ne_zero _ nz) yn,mem_univ _⟩
    have he : U.filter (· ∈ T i) = T i := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hx => sub hx))
    simp only [f,← sum_filter,he,sum_const,smul_eq_mul,mul_one]
    exact card_image_of_injOn (fun _ _ _ _ eq => mul_left_cancel₀ (pow_ne_zero i nz) eq)
  have cyc (x : ZMod q) : ∑ i ∈ range (2*t+1), f x i ≤ t := by
    have adj (i : ℕ) : f x i + f x (i+1) ≤ 1 := by
      have ex (a : x ∈ T i) (b : x ∈ T (i+1)) : False := by
        obtain ⟨y,hy,e⟩ := mem_image.mp a
        obtain ⟨z,hz,g⟩ := mem_image.mp b
        rw [pow_succ,mul_assoc,← e] at g
        exact (h z hz).2 ((mul_left_cancel₀ (pow_ne_zero i nz) g).symm ▸ hy)
      unfold f
      split <;> split <;> first | omega | solve_by_elim
    have wrap : f x (2*t+1) = f x 0 := by simp [f,T,order]
    have k := path (f x) adj (2*t+1)
    omega
  calc
    _ = ∑ _i ∈ range (2*t+1), S.card := by simp
    _ = ∑ i ∈ range (2*t+1), ∑ x ∈ U, f x i := sum_congr rfl (fun i _ => (size i).symm)
    _ = ∑ x ∈ U, ∑ i ∈ range (2*t+1), f x i := sum_comm
    _ ≤ ∑ _x ∈ U, t := sum_le_sum (fun x _ => cyc x)
    _ = _ := by simp [U,card_erase_of_mem,ZMod.card]

/-- Count a block E in a power kernel twice, a pivot outside it twice,
    and all other active factors in R once. Repetitions are allowed. -/
theorem force {p N a m t : ℕ} {R E : List ℕ}
    (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q)
    (div : (R ++ a :: E).prod ∣ N)
    (actE : ∀ b ∈ E, Active (-(p : ZMod q)) b)
    (actR : ∀ b ∈ R, Active (-(p : ZMod q)) b)
    (inside : ∀ b ∈ E, (b : ZMod q)^m = 1)
    (nz : (a : ZMod q) ≠ 0) (out : (a : ZMod q)^m ≠ 1)
    (order : (-(p : ZMod q))^(2*t+1) = 1)
    (big : (q-1)*t < (2*t+1)*(2*(E.length+1)+R.length)) : Sol p := by
  by_contra fail
  have bad := noSol hp hN row div fail
  obtain ⟨r,s⟩ := growth R (a::E) bad actR
  have es : Miss (-(p : ZMod q)) (supp q (E ++ [])) := by
    rw [List.append_nil]
    exact shrink (a := a) s
  have e := (growth E [] es actE).1
  rw [List.append_nil,show supp q [] = {1} from rfl,card_singleton] at e
  rw [doubled nz out inside] at r
  have low : 2*(E.length+1)+R.length ≤ (supp q (R ++ a :: E)).card := by omega
  exact (Nat.not_lt_of_le ((Nat.mul_le_mul_left _ low).trans (capacity bad order))) big

#check force
#print axioms split
#print axioms noSol
#print axioms growth
#print axioms doubled
#print axioms capacity
#print axioms force

/- Automatic version. Periods are computed only in the proof by contradiction. -/
def Fixes (S : Finset (ZMod q)) (c : ZMod q) :=
  ∀ x ∈ S, c*x ∈ S

noncomputable def periods (S : Finset (ZMod q)) : Finset (ZMod q) :=
  by classical exact univ.filter (fun c => Fixes S c)

theorem fixes_iff {S : Finset (ZMod q)} {c : ZMod q} :
    c ∈ periods S ↔ Fixes S c := by simp [periods]

def expand (J : Finset (ZMod q)) : List ℕ → Finset (ZMod q)
  | [] => J
  | b :: L => step b (expand J L)

theorem preserve {c : ZMod q} {S : Finset (ZMod q)} (a : ℕ)
    (h : Fixes S c) : Fixes (step a S) c := by
  intro x hx
  rcases mem_union.mp hx with m|m
  · exact mem_union_left _ (h x m)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp m
  rw [mul_left_comm]
  exact mem_union_right _ (mem_image_of_mem _ (h y hy))

theorem expand_eq (L : List ℕ) (J : Finset (ZMod q)) (x : ZMod q) :
    x ∈ expand J L ↔ ∃ c ∈ J, ∃ y ∈ supp q L, x = c*y := by
  induction L generalizing x with
  | nil => simp [expand,supp]
  | cons b L ih =>
    rw [expand,step,mem_union,supp,step]
    constructor
    · rintro (h|h)
      · obtain ⟨c,hc,y,hy,rfl⟩ := (ih x).mp h
        exact ⟨c,hc,y,mem_union_left _ hy,rfl⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨c,hc,y,hy,rfl⟩ := (ih u).mp hu
      exact ⟨c,hc,b*y,mem_union_right _ (mem_image_of_mem _ hy),mul_left_comm _ _ _⟩
    · rintro ⟨c,hc,y,hy,rfl⟩
      rcases mem_union.mp hy with h|h
      · exact Or.inl ((ih _).mpr ⟨c,hc,y,h,rfl⟩)
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      rw [mul_left_comm]
      exact Or.inr (mem_image_of_mem _ ((ih _).mpr ⟨c,hc,u,hu,rfl⟩))

theorem expand_final (L : List ℕ) :
    expand (periods (supp q L)) L = supp q L := by
  ext x
  rw [expand_eq]
  constructor
  · rintro ⟨c,hc,y,hy,rfl⟩
    exact (fixes_iff.mp hc) y hy
  · intro h
    exact ⟨1,fixes_iff.mpr (by intro y hy; simpa using hy),x,h,(one_mul _).symm⟩

theorem closed_expand {B : Finset (ZMod q)} {c : ZMod q} (hc : c ∈ periods B)
    (L : List ℕ) : Fixes (expand (periods B) L) c := by
  induction L with
  | nil =>
    intro y hy
    apply fixes_iff.mpr
    intro x hx
    rw [mul_assoc]
    exact (fixes_iff.mp hc) _ ((fixes_iff.mp hy) _ hx)
  | cons b L ih => exact preserve b ih

theorem fix_back {c : ZMod q} {S : Finset (ZMod q)}
    (nz : c ≠ 0) (hc : Fixes S c) (x : ZMod q) (h : c*x ∈ S) : x ∈ S := by
  have eq : S.image (c * ·) = S := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact hc z hz
    · rw [card_image_of_injOn (fun _ _ _ _ h => mul_left_cancel₀ nz h)]
  rw [← eq] at h
  obtain ⟨z,hz,e⟩ := mem_image.mp h
  exact mul_left_cancel₀ nz e ▸ hz

theorem jump {B : Finset (ZMod q)} {L : List ℕ} {a : ℕ}
    (no : (0 : ZMod q) ∉ B) (one : (1 : ZMod q) ∈ B)
    (sub : step a (expand (periods B) L) ⊆ B)
    (change : ¬Fixes (expand (periods B) L) (a : ZMod q)) :
    (expand (periods B) L).card + (periods B).card ≤
      (step a (expand (periods B) L)).card := by
  let S := expand (periods B) L
  unfold Fixes at change
  push Not at change
  obtain ⟨x,hx,bad⟩ := change
  let u := (a : ZMod q)*x
  have hu : u ∈ step a S := mem_union_right _ (mem_image_of_mem _ hx)
  have un : u ≠ 0 := fun h => no (h ▸ sub hu)
  let T := (periods B).image (· * u)
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro y hy ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
    have cn : c ≠ 0 := by
      intro h
      have := (fixes_iff.mp hc) 1 one
      simp [h,no] at this
    exact bad (fix_back cn (closed_expand hc L) u hy)
  have le : S ∪ T ⊆ step a S := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact mem_union_left _ h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact preserve a (closed_expand hc L) u hu
  have bound := card_le_card le
  rw [card_union_of_disjoint dis,show T.card = (periods B).card from
    card_image_of_injOn (fun _ _ _ _ h => mul_right_cancel₀ un h)] at bound
  exact bound

def outside (J : Finset (ZMod q)) : List ℕ → ℕ
  | [] => 0
  | a :: L => outside J L + if (a : ZMod q) ∈ J then 0 else 1

theorem block {B : Finset (ZMod q)} (L R : List ℕ)
    (no : (0 : ZMod q) ∉ B) (one : (1 : ZMod q) ∈ B)
    (sub : expand (periods B) (L ++ R) ⊆ B)
    (lift : ∀ c, Fixes (expand (periods B) (L ++ R)) c → c ∈ periods B) :
    (expand (periods B) R).card + outside (periods B) L * (periods B).card ≤
      (expand (periods B) (L ++ R)).card ∧
    expand (periods B) R ⊆ B ∧
    ∀ c, Fixes (expand (periods B) R) c → c ∈ periods B := by
  induction L with
  | nil => exact ⟨by simp [outside],sub,lift⟩
  | cons a L ih =>
    rw [List.cons_append,expand] at sub lift ⊢
    obtain ⟨le,rest⟩ := ih (fun _ h => sub (mem_union_left _ h))
      (fun c h => lift c (preserve a h))
    refine ⟨?_,rest⟩
    rw [outside]
    split
    · rw [add_zero]
      exact le.trans (card_le_card subset_union_left)
    · rename_i out
      have j := jump no one sub (fun f => out (lift _ (preserve a f)))
      rw [add_mul,one_mul,← add_assoc]
      exact (Nat.add_le_add_right le _).trans j

theorem period_pow {B : Finset (ZMod q)} {c : ZMod q}
    (hc : c ∈ periods B) (k : ℕ) : c^k ∈ periods B := by
  apply fixes_iff.mpr
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ',mul_assoc]
    exact (fixes_iff.mp hc) _ (ih x hx)

theorem obstruction {p N a m t : ℕ} {R E : List ℕ}
    (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q)
    (div : (R ++ a :: E).prod ∣ N)
    (half : q-1 = m*2)
    (inside : ∀ b ∈ E, (b : ZMod q)^m = 1)
    (nz : (a : ZMod q) ≠ 0) (out : (a : ZMod q)^m ≠ 1)
    (order : (-(p : ZMod q))^(2*t+1) = 1) (fail : ¬Sol p) :
    ∃ J : Finset (ZMod q), 1 ∈ J ∧ -(p : ZMod q) ∉ J ∧
      (∀ c ∈ J, c^m = 1) ∧ (∀ c ∈ J, ∀ d ∈ J, c*d ∈ J) ∧
      (2*t+1)*((2*(outside J E+1)+outside J R)*J.card) ≤ (q-1)*t := by
  have dich (x : ZMod q) (hx : x ≠ 0) : x^m = 1 ∨ x^m = -1 := by
    have f := ZMod.pow_card_sub_one_eq_one hx
    rw [half,pow_mul] at f
    exact sq_eq_one_iff.mp f
  let B := supp q (R ++ a :: E)
  let J := periods B
  have h : Miss (-(p : ZMod q)) B := noSol hp hN row div fail
  have one : (1 : ZMod q) ∈ B := one_mem_supp _
  have no : (0 : ZMod q) ∉ B := by
    intro z
    exact (h 0 z).1 (by simpa using z)
  have sub : J ⊆ B := by
    intro c hc
    simpa using (fixes_iff.mp hc) 1 one
  have jpow : ∀ c ∈ J, c^m = 1 := by
    intro c hc
    rcases dich c (fun e => no (e ▸ sub hc)) with e|e
    · exact e
    exact False.elim ((h 1 one).1 (e ▸ sub (period_pow hc m)))
  refine ⟨J,fixes_iff.mpr (by intro x hx; simpa using hx),?_,jpow,?_,?_⟩
  · intro z
    exact (h 1 one).2 (by simpa using sub z)
  · intro c hc d hd
    apply fixes_iff.mpr
    intro x hx
    rw [mul_assoc]
    exact (fixes_iff.mp hc) _ ((fixes_iff.mp hd) _ hx)
  have eq : expand J (R ++ a :: E) = B := expand_final _
  obtain ⟨gr,s,l⟩ := block R (a::E) no one (by rw [expand_final])
    (by rw [expand_final]; exact fun _ k => fixes_iff.mpr k)
  have e := (block E [] no one (by
    rw [List.append_nil]
    exact fun _ k => s (mem_union_left _ k)) (by
    rw [List.append_nil]
    exact fun c k => l c (preserve a k))).1
  rw [List.append_nil,expand] at e
  have ker : ∀ x ∈ expand J E, x^m = 1 := by
    have aux (A : List ℕ) (u : ∀ b ∈ A, (b : ZMod q)^m = 1) :
        ∀ x ∈ expand J A, x^m = 1 := by
      induction A with
      | nil => exact jpow
      | cons b A ih =>
        have rest := ih (fun d hd => u d (List.mem_cons_of_mem _ hd))
        intro x hx
        rcases mem_union.mp hx with k|k
        · exact rest x k
        obtain ⟨y,hy,rfl⟩ := mem_image.mp k
        rw [mul_pow,u b (by simp),rest y hy,one_mul]
    exact aux E inside
  have dis : Disjoint (expand J E) ((expand J E).image ((a : ZMod q) * ·)) := by
    apply disjoint_left.mpr
    intro x hx ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    have v := ker _ hx
    rw [mul_pow,ker _ hy,mul_one] at v
    exact out v
  have db : (expand J (a :: E)).card = 2*(expand J E).card := by
    rw [expand,step,card_union_of_disjoint dis,
      card_image_of_injOn (fun _ _ _ _ k => mul_left_cancel₀ nz k),two_mul]
  have lower : (2*(outside J E+1)+outside J R)*J.card ≤ B.card := by
    rw [← eq]
    refine le_trans ?_ gr
    rw [add_mul,mul_assoc,add_mul,one_mul,db]
    apply Nat.add_le_add_right; apply Nat.mul_le_mul_left; rw [add_comm]; exact e
  exact (Nat.mul_le_mul_left _ lower).trans (capacity h order)

#check obstruction
#print axioms jump
#print axioms block
#print axioms obstruction

/-- A real missed row right at the threshold. This is a local miss only. -/
theorem boundary : ∀ d ∈ ([1,3,17,51] : List ℕ), ∀ b ∈ ([1,3,17,51] : List ℕ),
    ¬ 11 ∣ d+b ∧ ¬ 11 ∣ d+193*b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro d hd b hb
  rcases hd with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> decide

theorem control : Sol 917641 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply force (q := 23) (N := 229416) (m := 11) (t := 5)
    (R := [11,79]) (a := 11) (E := [2,2,2,3]) (by decide) (by decide)
    (by decide) (by decide)
  · intro b hb
    simp at hb
    rcases hb with rfl|rfl
    · exact ⟨7,by decide⟩
    · exact ⟨5,by decide⟩
  · intro b hb
    simp at hb
    rcases hb with rfl|rfl <;> exact ⟨11,by decide⟩
  · intro b hb
    simp at hb
    rcases hb with rfl|rfl <;> decide
  all_goals decide

#print axioms boundary
#print axioms control
end Joint

namespace Joint
variable {q : ℕ} [Fact q.Prime]

/-- A dense block of divisors in a power kernel forces a solution.
    The complementary factor moves the entire block outside the kernel. -/
theorem wideBlock {p N m t : ℕ} {E : List ℕ}
    (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q)
    (div : E.prod ∣ N) (inside : ∀ b ∈ E, (b : ZMod q)^m = 1)
    (out : (N : ZMod q)^m ≠ 1) (order : (-(p : ZMod q))^(2*t+1) = 1)
    (wide : (q-1)*t < (2*t+1)*(2*(supp q E).card)) : Sol p := by
  obtain ⟨a,ha⟩ := div
  have eq : (a::E).prod = N := by rw [List.prod_cons,mul_comm,← ha]
  have off : (a : ZMod q)^m ≠ 1 := by
    have u (L : List ℕ) (h : ∀ b ∈ L, (b : ZMod q)^m = 1) :
        (L.prod : ZMod q)^m = 1 := by
      induction L with
      | nil => simp
      | cons b L ih =>
        rw [List.prod_cons,Nat.cast_mul,mul_pow,h b (by simp),one_mul]
        exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    intro k
    apply out
    rw [ha,Nat.cast_mul,mul_pow,u E inside,k,one_mul]
  by_contra fail
  have bad := noSol hp hN row (dvd_of_eq eq) fail
  have nz : (a : ZMod q) ≠ 0 := by
    intro h
    have z : (0 : ZMod q) ∈ supp q (a::E) := by
      rw [supp,step]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1,one_mem_supp _,by simp [h]⟩)
    exact (bad 0 z).1 (by simpa using z)
  have cap := capacity bad order
  rw [doubled nz off inside] at cap
  exact Nat.not_lt_of_le cap wide

/-- Only a fixed divisor block is needed, regardless of the remaining factors. -/
theorem at23 {p N : ℕ} (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+23)
    (div : 18 ∣ N) (off : (N : ZMod 23)^11 ≠ 1)
    (ord : (-(p : ZMod 23))^11 = 1) : Sol p := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply wideBlock (E := [2,3,3]) (m := 11) (t := 5) hp hN row div _ off ord
  · decide +kernel
  · intro b hb
    simp at hb
    rcases hb with rfl|rfl <;> decide

theorem repair : Sol 1201 :=
  at23 (N := 306) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#check wideBlock
#check at23
#print axioms wideBlock
#print axioms at23
#print axioms repair
end Joint

namespace Joint
/-- Lift the pair at 3361 to its progression. This is a fixed recipe. -/
theorem lift383 (s : ℕ) : Sol (468*s+85) := by
  let p := 468*s+85
  let N := 117*(s+1)
  have row : 4*N = p+383 := by unfold N p; ring
  have ha : s+1 ∣ N := dvd_mul_left _ _
  have hb : 9 ∣ N := dvd_mul_of_dvd_left (by decide : 9 ∣ 117) _
  have h : 383 ∣ (s+1)+p*9 := ⟨11*s+2,by unfold p; ring⟩
  exact split (by omega) (by unfold N; omega) row
    (dvd_mul_of_dvd_right ha p) (Nat.mul_dvd_mul_left p hb) h

#check lift383
#print axioms lift383
end Joint
