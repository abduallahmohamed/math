import Joint

/- Residue placement at a prime shift. The sign is measured relative to h*p^i.
   Complementation sends index i to k-i and changes the sign. -/
namespace Placement
open Finset Joint
variable {q : ℕ} [Fact q.Prime]

def Blank (S : Finset (ZMod q)) (x : ZMod q) : Prop := x ∉ S ∧ -x ∉ S
def Opp (S : Finset (ZMod q)) (x y : ZMod q) : Prop :=
  (x ∈ S ∧ -y ∈ S) ∨ (-x ∈ S ∧ y ∈ S)
def Closed (S : Finset (ZMod q)) (n : ZMod q) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, x*y = n

theorem complement (L : List ℕ) : Closed (supp q L) (L.prod : ZMod q) := by
  induction L with
  | nil =>
    intro x hx
    simp [supp] at hx
    exact ⟨1,one_mem_supp _,by simp [hx]⟩
  | cons a L ih =>
    intro x hx
    rw [List.prod_cons,Nat.cast_mul]
    rcases mem_union.mp hx with h|h
    · obtain ⟨y,hy,e⟩ := ih x h
      exact ⟨a*y,mem_union_right _ (mem_image_of_mem _ hy),by rw [mul_left_comm,e]⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,e⟩ := ih u hu
    exact ⟨y,mem_union_left _ hy,by rw [mul_assoc,e]⟩

theorem lost {S : Finset (ZMod q)} {p h : ZMod q} {i j : ℕ}
    (miss : Miss (-p) S) (ij : i < j)
    (start : h*p^i ∈ S) (stop : -(h*p^j) ∈ S) :
    ∃ z, i < z ∧ z < j ∧ Blank S (h*p^z) := by
  by_contra! none
  have walk (n : ℕ) (lo : i ≤ n) (hi : n ≤ j) : h*p^n ∈ S := by
    induction n, lo using Nat.le_induction with
    | base => exact start
    | succ n lo ih =>
      have prev := ih (by omega)
      have neg : -(h*p^(n+1)) ∉ S := by
        rw [show -(h*p^(n+1)) = -p*(h*p^n) by rw [pow_succ]; ring]
        exact (miss _ prev).2
      by_cases e : n+1 = j
      · rw [e] at neg
        exact False.elim (neg stop)
      by_contra nope
      exact none (n+1) (by omega) (by omega) ⟨nope,neg⟩
  exact (miss _ (walk j ij.le le_rfl)).1 stop

theorem gap {S : Finset (ZMod q)} {p h : ZMod q} {i j : ℕ}
    (miss : Miss (-p) S) (ij : i < j)
    (op : Opp S (h*p^i) (h*p^j)) :
    ∃ z, i < z ∧ z < j ∧ Blank S (h*p^z) := by
  rcases op with ⟨a,b⟩|⟨a,b⟩
  · exact lost miss ij a b
  obtain ⟨z,lo,hi,hz⟩ := lost (h := -h) miss ij (by simpa using a) (by simpa using b)
  simp only [Blank,neg_mul,neg_neg] at hz
  exact ⟨z,lo,hi,hz.2,hz.1⟩

theorem center {S : Finset (ZMod q)} {h p : ZMod q} (hn : h ≠ 0)
    (cl : Closed S (-(h^2))) (miss : Miss (-p) S) : Blank S h := by
  constructor
  · intro a
    obtain ⟨y,hy,e⟩ := cl h a
    rw [sq,← mul_neg] at e
    exact (miss _ a).1 (mul_left_cancel₀ hn e ▸ hy)
  · intro a
    obtain ⟨y,hy,e⟩ := cl (-h) a
    rw [neg_mul,neg_inj,sq] at e
    have hh : h ∈ S := mul_left_cancel₀ hn e ▸ hy
    exact (miss _ hh).1 a

theorem reflect {S : Finset (ZMod q)} {x y n : ZMod q}
    (nz : y ≠ 0) (cl : Closed S n) (prod : x*y = n)
    (b : Blank S x) : Blank S y := by
  constructor
  · intro m
    obtain ⟨u,hu,e⟩ := cl y m
    rw [← prod,mul_comm x y] at e
    exact b.1 (mul_left_cancel₀ nz e ▸ hu)
  · intro m
    obtain ⟨u,hu,e⟩ := cl (-y) m
    rw [← prod,neg_mul,neg_eq_iff_eq_neg,← neg_mul,mul_comm (-x)] at e
    exact b.2 (mul_left_cancel₀ nz e ▸ hu)

theorem pack {S : Finset (ZMod q)} {p : ZMod q} (miss : Miss (-p) S)
    (two : (2 : ZMod q) ≠ 0)
    (K : Finset ℕ) (f : ℕ → ZMod q)
    (nz : ∀ i ∈ K, f i ≠ 0)
    (sep : ∀ i ∈ K, ∀ j ∈ K, (f i)^2 = (f j)^2 → i = j)
    (vac : ∀ i ∈ K, Blank S (f i)) :
    2*(S.card + K.card) ≤ q-1 := by
  let U := S ∪ K.image f
  have no : ∀ x ∈ U, -x ∉ U := by
    intro x hx h
    rcases mem_union.mp hx with a|a
    · rcases mem_union.mp h with b|b
      · exact (miss _ a).1 b
      obtain ⟨j,hj,e⟩ := mem_image.mp b
      exact (vac j hj).2 (by simpa [e] using a)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    rcases mem_union.mp h with b|b
    · exact (vac i hi).2 b
    obtain ⟨j,hj,e⟩ := mem_image.mp b
    have eq := sep j hj i hi (by rw [e,neg_sq])
    subst j
    exact mul_ne_zero two (nz i hi) (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e)
  have n0 : 0 ∉ U := fun a => no _ a (by simpa using a)
  have sub : U ∪ U.image Neg.neg ⊆ (univ : Finset (ZMod q)).erase 0 := by
    intro x hx
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro e
    subst x
    rcases mem_union.mp hx with a|a
    · exact n0 a
    obtain ⟨z,hz,eq⟩ := mem_image.mp a
    exact n0 ((neg_eq_zero.mp eq) ▸ hz)
  have dis : Disjoint U (U.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x hx ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact no y hy hx
  have sz : U.card = S.card + K.card := by
    have d : Disjoint S (K.image f) := by
      apply disjoint_left.mpr
      intro x hx ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact (vac i hi).1 hx
    rw [show U = S ∪ K.image f from rfl,card_union_of_disjoint d,
      card_image_of_injOn (fun i hi j hj e => sep i hi j hj (congrArg (· ^ 2) e))]
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn (fun _ _ _ _ e => neg_injective e),
    sz,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,← two_mul] at le
  exact le

end Placement

namespace Placement
open Finset Joint
variable {q : ℕ} [Fact q.Prime]

/-- A family of non-overlapping intervals with opposite endpoint colors.
    Adjacent intervals may share an endpoint. -/
def Changes (S : Finset (ZMod q)) (p h : ZMod q) (t : ℕ)
    (A : Finset ℕ) (b : ℕ → ℕ) : Prop :=
  (∀ i ∈ A, 1 ≤ i ∧ i < b i ∧ b i ≤ t ∧ Opp S (h*p^i) (h*p^(b i))) ∧
  (∀ i ∈ A, ∀ j ∈ A, i < j → b i ≤ j)

theorem deficit {S : Finset (ZMod q)} {p h : ZMod q} {t : ℕ}
    {A : Finset ℕ} {b : ℕ → ℕ}
    (two : (2 : ZMod q) ≠ 0) (hn : h ≠ 0)
    (cl : Closed S (-(h^2))) (miss : Miss (-p) S)
    (wrap : p^(2*t+1) = -1) (ord : orderOf (p^2) = 2*t+1)
    (chg : Changes S p h t A b) :
    2*(S.card + (2*A.card+1)) ≤ q-1 := by
  let k := 2*t+1
  let f := fun i : ℕ => h*p^i
  have pn : p ≠ 0 := by
    intro he
    simp [he,pow_succ] at wrap
  have fn (i : ℕ) : f i ≠ 0 := mul_ne_zero hn (pow_ne_zero i pn)
  have ex : ∀ i ∈ A, ∃ z, i < z ∧ z < b i ∧ Blank S (f z) := by
    intro i hi
    obtain ⟨_,u,_,v⟩ := chg.1 i hi
    exact gap miss u v
  choose! z hz using ex
  have lt (i) (hi : i ∈ A) (j) (hj : j ∈ A) (e : i < j) : z i < z j := by
    have l := (hz i hi).2.1
    have r := (hz j hj).1
    have u := chg.2 i hi j hj e
    omega
  let X := A.image z
  have xc : X.card = A.card := by
    apply card_image_of_injOn
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((lt i hi j hj h).ne e)
    · exact h
    · exact False.elim ((lt j hj i hi h).ne e.symm)
  have good (i : ℕ) (hi : i ∈ X) : 0 < i ∧ i ≤ t ∧ Blank S (f i) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨l,u,v⟩ := hz j hj
    have c := (chg.1 j hj).2.2.1
    exact ⟨by omega,by omega,v⟩
  let Y := X.image (k - ·)
  have yc : Y.card = X.card := by
    apply card_image_of_injOn
    intro i hi j hj e
    have a := (good i hi).2.1
    have d := (good j hj).2.1
    dsimp [k] at e
    omega
  have mirror (i : ℕ) (hi : i ∈ Y) : t < i ∧ i < k ∧ Blank S (f i) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨l,u,v⟩ := good j hj
    have kt : k = 2*t+1 := rfl
    refine ⟨by omega, by omega,reflect (fn _) cl ?_ v⟩
    dsimp [f]
    rw [mul_mul_mul_comm,← pow_add, Nat.add_sub_of_le (show j ≤ k by omega),
      show p^k = -1 from wrap]
    ring
  let K := insert 0 (X ∪ Y)
  have d : Disjoint X Y := by
    exact disjoint_left.mpr (fun i a c => (not_lt_of_ge (good i a).2.1) (mirror i c).1)
  have zero : 0 ∉ X ∪ Y := by
    intro z0
    rcases mem_union.mp z0 with g|g
    · exact Nat.lt_irrefl _ (good 0 g).1
    · exact Nat.not_lt_zero _ (mirror 0 g).1
  have count : K.card = 2*A.card+1 := by
    rw [show K = insert 0 (X ∪ Y) from rfl,card_insert_of_notMem zero,
      card_union_of_disjoint d,yc,xc,two_mul]
  have info (i) (hi : i ∈ K) : i < k ∧ Blank S (f i) := by
    have kt : k = 2*t+1 := rfl
    rcases mem_insert.mp hi with rfl|g
    · exact ⟨by omega,by simpa [f] using center hn cl miss⟩
    rcases mem_union.mp g with a|a
    · obtain ⟨_,u,v⟩ := good i a
      exact ⟨by omega,v⟩
    exact (mirror i a).2
  rw [← count]
  refine pack miss two K f (fun i _ => fn i) ?_ (fun i a => (info i a).2)
  intro i hi j hj eq
  dsimp [f] at eq
  rw [mul_pow,mul_pow,pow_right_comm p i,pow_right_comm p j] at eq
  have a : i < orderOf (p^2) := ord.symm ▸ (info i hi).1
  have c : j < orderOf (p^2) := ord.symm ▸ (info j hj).1
  exact pow_injOn_Iio_orderOf a c (mul_left_cancel₀ (pow_ne_zero _ hn) eq)

theorem force {p N t : ℕ} {h : ZMod q} {A : Finset ℕ} {b : ℕ → ℕ} {L : List ℕ}
    (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q) (prod : L.prod = N)
    (two : (2 : ZMod q) ≠ 0) (hn : h ≠ 0) (root : (N : ZMod q) = -(h^2))
    (wrap : (p : ZMod q)^(2*t+1) = -1) (ord : orderOf ((p : ZMod q)^2) = 2*t+1)
    (chg : Changes (supp q L) (p : ZMod q) h t A b)
    (big : q-1 < 2*((supp q L).card + (2*A.card+1))) : Sol p := by
  by_contra no
  have cl : Closed (supp q L) (-(h^2)) := by rw [← root,← prod]; exact complement L
  exact Nat.not_lt_of_ge (deficit two hn cl (noSol hp hN row (dvd_of_eq prod) no)
    wrap ord chg) big

#print axioms complement
#print axioms deficit
#print axioms force
#check force
end Placement

namespace Placement
open Finset Joint

def A71 : Finset ℕ := {1,4,7,10,12,14}
def ends (i : ℕ) := if i = 10 ∨ i = 12 then i+2 else i+3
def L71 : List ℕ := [2,2,3,3,3,7]
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

theorem pins : Changes (supp 71 L71) 2953 5 17 A71 ends := by
  unfold Changes Opp
  decide +kernel

theorem separated : Sol 2953 := by
  refine Placement.force (q := 71) (N := 756) (L := L71) (h := 5) (t := 17)
    (A := A71) (b := ends) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) ?_ ?_ (by decide +kernel)
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel)
    intro l hl hd
    have c : l ∣ 5 ∨ l ∣ 7 := hl.dvd_mul.mp (show l ∣ 5*7 from hd)
    have e : l = 5 ∨ l = 7 := c.imp
      (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 5)).mp
      (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp
    rcases e with rfl | rfl <;> decide +kernel
  · exact pins

def mass (s : ℕ) :=
  ((supp 71 L71).filter (fun x => -((2953 : ZMod 71)^s*x) ∈ supp 71 L71)).card

theorem counts : (supp 71 L71).card = 24 ∧ mass 0 = 0 ∧ mass 2 = 11 ∧ mass 3 = 20 := by
  decide +kernel

theorem priorBound (s : ℕ) (hs : 2 ≤ s) :
    mass s ≤ (s-1)*(35-(supp 71 L71).card) := by
  obtain ⟨size,_,two,three⟩ := counts
  have h : mass s ≤ (supp 71 L71).card := card_filter_le _ _
  rw [size] at h ⊢
  by_cases u : s = 2
  · subst s; rw [two]
  by_cases v : s = 3
  · subst s; rw [three]; decide
  omega

#print axioms pins
#print axioms counts
#print axioms priorBound
#print axioms separated
end Placement
