import Placement
import Mathlib.Tactic.FieldSimp

namespace Moments
open Finset Joint Placement
variable {q : ℕ} [Fact q.Prime]

def cross (S : Finset (ZMod q)) (p : ZMod q) (i : ℕ) :=
  S.filter (fun x => -(p^i*x) ∈ S)
def alone (S : Finset (ZMod q)) (p : ZMod q) :=
  S.filter (fun x => p*x ∉ S ∧ x/p ∉ S)
def left (S : Finset (ZMod q)) (p : ZMod q) :=
  (cross S p 2).filter (fun x => x/p ∈ S)
def right (S : Finset (ZMod q)) (p : ZMod q) :=
  (cross S p 3).filter (fun x => p*x ∈ S)
def both (S : Finset (ZMod q)) (p : ZMod q) :=
  cross S p 2 ∩ cross S p 3
def leftover (S : Finset (ZMod q)) (p : ZMod q) :=
  (cross S p 3) \ (right S p ∪ both S p)
def unused (S : Finset (ZMod q)) (p : ZMod q) :=
  (alone S p) \ (cross S p 2)


variable {S : Finset (ZMod q)} {p n : ZMod q}

theorem flip (cl : Closed S n) (nn : n ≠ 0) {x : ZMod q} (hx : x ∈ S) :
    n/x ∈ S := by
  obtain ⟨y,hy,e⟩ := cl x hx
  have xn : x ≠ 0 := by intro h; simp [h, nn.symm] at e
  rwa [← e,mul_div_cancel_left₀ _ xn]

theorem shift (S : Finset (ZMod q)) (pn : p ≠ 0) :
    (left S p).card = (right S p).card := by
  refine card_bij' (fun x _ => x/p) (fun y _ => p*y) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    have e : p^3*(x/p) = p^2*x := by field_simp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,by rw [e]; exact v⟩,by rwa [mul_div_cancel₀ _ pn]⟩
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    obtain ⟨u,v⟩ := mem_filter.mp hy
    have e : p^2*(p*y) = p^3*y := by ring
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,by rw [e]; exact v⟩,by rwa [mul_div_cancel_left₀ _ pn]⟩
  · exact fun x _ => mul_div_cancel₀ _ pn
  · exact fun y _ => mul_div_cancel_left₀ _ pn

theorem reverse (cl : Closed S n) (pn : p ≠ 0) (nn : n ≠ 0) :
    (right S p).card = (both S p).card := by
  let f := fun x : ZMod q => n / (-(p^3*x))
  have rev (x : ZMod q) (hx : x ∈ cross S p 3) : f x ∈ cross S p 3 := by
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have e : -(p^3*f x) = n/x := by unfold f; field_simp
    exact mem_filter.mpr ⟨flip cl nn b,by rw [e]; exact flip cl nn a⟩
  have inv (x : ZMod q) (hx : x ∈ cross S p 3) : f (f x) = x := by
    have u := (mem_filter.mp hx).1
    have xn : x ≠ 0 := by
      intro h
      obtain ⟨y,_,e⟩ := cl x u
      simp [h,nn.symm] at e
    unfold f
    field_simp
  refine card_bij' (fun x _ => f x) (fun y _ => f y) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have e : -(p^2*f x) = n/(p*x) := by unfold f; field_simp
    have h := rev x a
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1, by rw [e]; exact flip cl nn b⟩,h⟩
  · intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have e : p*f x = n/(-(p^2*x)) := by unfold f; field_simp
    exact mem_filter.mpr ⟨rev x b,by rw [e]; exact flip cl nn (mem_filter.mp a).2⟩
  · exact fun x hx => inv x (mem_filter.mp hx).1
  · exact fun x hx => inv x (mem_inter.mp hx).2

theorem blocked (miss : Miss (-p) S) {x : ZMod q} (h : x ∈ cross S p 2) :
    p*x ∉ S := by
  intro a
  apply (miss _ a).2
  rw [show -p*(p*x) = -(p^2*x) by ring]
  exact (mem_filter.mp h).2

theorem localBalance (cl : Closed S n) (pn : p ≠ 0) (nn : n ≠ 0)
    (no : ∀ x ∈ cross S p 2, p*x ∉ S) :
    (cross S p 3).card + 2*(alone S p).card =
    2*(cross S p 2).card + 2*(unused S p).card + (leftover S p).card := by
  have dis : Disjoint (right S p) (both S p) := by
    apply disjoint_left.mpr
    intro x a b
    exact no _ (mem_inter.mp b).1 (mem_filter.mp a).2
  have sub : right S p ∪ both S p ⊆ cross S p 3 := by
    intro x h
    exact (mem_union.mp h).elim (fun v => (mem_filter.mp v).1) (fun v => (mem_inter.mp v).2)
  have t := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis] at t
  have eq : cross S p 2 \ left S p = alone S p ∩ cross S p 2 := by
    ext x
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp a).1,no _ a,
        fun u => b (mem_filter.mpr ⟨a,u⟩)⟩,a⟩
    · intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨b,fun u => (mem_filter.mp a).2.2 (mem_filter.mp u).2⟩
  have c := card_sdiff_add_card_eq_card (show left S p ⊆ cross S p 2 from filter_subset _ _)
  rw [eq] at c
  have l := card_sdiff_add_card_inter (alone S p) (cross S p 2)
  have s := shift S pn
  have r := reverse cl pn nn
  unfold unused leftover
  omega

theorem balance (cl : Closed S n) (pn : p ≠ 0) (nn : n ≠ 0)
    (miss : Miss (-p) S) :
    (cross S p 3).card + 2*(alone S p).card =
    2*(cross S p 2).card + 2*(unused S p).card + (leftover S p).card :=
  localBalance cl pn nn (fun _ => blocked miss)

theorem exposed (cl : Closed S n) (pn : p ≠ 0) (nn : n ≠ 0)
    (bad : (cross S p 3).card + 2*(alone S p).card ≠
    2*(cross S p 2).card + 2*(unused S p).card + (leftover S p).card) :
    ∃ x ∈ S, p*x ∈ S ∧ (-p)*(p*x) ∈ S := by
  by_contra! fail
  apply bad
  apply localBalance cl pn nn
  intro x a b
  obtain ⟨u,v⟩ := mem_filter.mp a
  apply fail x u b
  rwa [show (-p)*(p*x) = -(p^2*x) by ring]

theorem evenAlone (cl : Closed S n) (pn : p ≠ 0) (nn : n ≠ 0)
    (ns : ∀ x : ZMod q, x^2 ≠ n) : Even (alone S p).card := by
  let f := fun x : ZMod q => n/x
  have inv (x : ZMod q) : f (f x) = x := by
    unfold f
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ nn]
  have stay (x : ZMod q) (h : x ∈ alone S p) : f x ∈ alone S p := by
    obtain ⟨a,b,c⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨flip cl nn a,?_,?_⟩
    · intro m
      apply c
      have e : n/(p*f x) = x/p := by unfold f; field_simp
      exact e ▸ flip cl nn m
    · intro m
      apply b
      have e : n/(f x/p) = p*x := by unfold f; field_simp
      exact e ▸ flip cl nn m
  let lt := fun x : ZMod q => x.val < (f x).val
  have ne (x : ZMod q) (h : x ∈ alone S p) : x.val ≠ (f x).val := by
    intro u
    have eq := ZMod.val_injective q u
    obtain ⟨y,_,e⟩ := cl x (mem_filter.mp h).1
    have xn : x ≠ 0 := by intro z; simp [z,nn.symm] at e
    exact ns x (by rw [sq,← (div_eq_iff xn).mp eq.symm])
  have eq : ((alone S p).filter lt).card = ((alone S p).filter (fun x => ¬lt x)).card := by
    refine card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_ (fun x _ => inv x) (fun x _ => inv x)
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨stay x a, by unfold lt; rw [inv]; exact not_lt_of_ge (le_of_lt b)⟩
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      have e := ne x a
      unfold lt at b
      exact mem_filter.mpr ⟨stay x a, by unfold lt; rw [inv]; omega⟩
  have h := card_filter_add_card_filter_not (s := alone S p) lt
  exact ⟨_,by rw [← eq] at h; exact h.symm⟩

#print axioms balance
#print axioms evenAlone
end Moments

namespace Moments
open Finset Joint Placement
variable {q : ℕ} [Fact q.Prime] {S : Finset (ZMod q)} {p n : ZMod q}

def ends (S : Finset (ZMod q)) (p : ZMod q) :=
  S.filter (fun x => p*x ∉ S)

/-- Each end of an occupied run needs a different blank modulo sign. -/
theorem vacancies (pn : p ≠ 0) (miss : Miss (-p) S) :
    2*(S.card+(ends S p).card) ≤ q-1 := by
  let B := (ends S p).image (p * ·)
  let U := S ∪ B
  have dis : Disjoint S B := by
    apply disjoint_left.mpr
    intro x a h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hy).2 a
  have size : U.card = S.card+(ends S p).card := by
    rw [show U = S ∪ B from rfl,card_union_of_disjoint dis]
    exact congrArg _ (card_image_of_injOn (fun _ _ _ _ h => mul_left_cancel₀ pn h))
  have no : ∀ x ∈ U, -x ∉ U := by
    intro x hx hy
    rcases mem_union.mp hx with a|a
    · rcases mem_union.mp hy with b|b
      · exact (miss _ a).1 b
      obtain ⟨y,m,e⟩ := mem_image.mp b
      exact (miss _ (mem_filter.mp m).1).2 (by rw [neg_mul,e,neg_neg]; exact a)
    obtain ⟨y,m,rfl⟩ := mem_image.mp a
    rcases mem_union.mp hy with b|b
    · exact (miss _ (mem_filter.mp m).1).2 (by rwa [neg_mul])
    obtain ⟨z,u,e⟩ := mem_image.mp b
    rw [← mul_neg] at e
    exact (miss _ (mem_filter.mp m).1).1 (mul_left_cancel₀ pn e ▸ (mem_filter.mp u).1)
  have zero : 0 ∉ U := fun h => no 0 h (by simpa using h)
  have le : U ∪ U.image Neg.neg ⊆ (univ : Finset (ZMod q)).erase 0 := by
    intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    subst x
    rcases mem_union.mp hx with h|h
    · exact zero h
    obtain ⟨z,hz,g⟩ := mem_image.mp h
    exact zero ((neg_eq_zero.mp g) ▸ hz)
  have d : Disjoint U (U.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x a h
    obtain ⟨y,b,rfl⟩ := mem_image.mp h
    exact no y b a
  have r := card_le_card le
  rw [card_union_of_disjoint d,card_image_of_injOn (fun _ _ _ _ e => neg_injective e),
    size,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,← two_mul] at r
  exact r

theorem full (pn : p ≠ 0) (miss : Miss (-p) S)
    (sat : q-1 ≤ 2*(S.card+(cross S p 2).card)) :
    unused S p = ∅ ∧ leftover S p = ∅ := by
  have a := vacancies pn miss
  have eq : cross S p 2 = ends S p := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,blocked miss hx⟩
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨v,w⟩ := mem_sdiff.mp hx
    obtain ⟨m,l,_⟩ := mem_filter.mp v
    exact w (by rw [eq]; exact mem_filter.mpr ⟨m,l⟩)
  · apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨v,w⟩ := mem_sdiff.mp hx
    by_cases h : p*x ∈ S
    · exact w (mem_union_left _ (mem_filter.mpr ⟨v,h⟩))
    have c : x ∈ cross S p 2 := by
      rw [eq]
      exact mem_filter.mpr ⟨(mem_filter.mp v).1,h⟩
    exact w (mem_union_right _ (mem_inter.mpr ⟨c,v⟩))

theorem parity (cl : Closed S n) (pn : p ≠ 0) (nn : n ≠ 0)
    (ns : ∀ x : ZMod q, x^2 ≠ n) (miss : Miss (-p) S)
    (sat : q-1 ≤ 2*(S.card+(cross S p 2).card)) :
    (cross S p 3).card % 4 = (2*(cross S p 2).card) % 4 := by
  obtain ⟨u,l⟩ := full pn miss sat
  obtain ⟨k,e⟩ := evenAlone cl pn nn ns
  have h := balance cl pn nn miss
  rw [u,l,card_empty] at h
  omega

#check balance
#check parity
#print axioms vacancies
#print axioms parity
end Moments

namespace Moments
open Finset Joint Placement

variable {q : ℕ} [Fact q.Prime] {S : Finset (ZMod q)} {p n : ZMod q}

theorem corrected (cl : Closed S n) (pn : p ≠ 0) (nn : n ≠ 0)
    (ns : ∀ x : ZMod q, x^2 ≠ n) (miss : Miss (-p) S) :
    (cross S p 3).card % 4 =
    (2*(cross S p 2).card + 2*(unused S p).card + (leftover S p).card) % 4 := by
  obtain ⟨k,e⟩ := evenAlone cl pn nn ns
  rw [← balance cl pn nn miss,e]
  omega

local instance : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance : Fact (Nat.Prime 383) := ⟨by decide +kernel⟩

theorem parity2953 : Sol 2953 := by
  by_contra bad
  have m := noSol (q := 71) (N := 756) (L := L71) (by decide : 0 < 2953)
    (by decide) (by decide) (by decide) bad
  have ns : ∀ x : ZMod 71, x^2 ≠ (L71.prod : ZMod 71) := by decide +kernel
  have a := parity (complement L71) (by decide) (by decide) ns m (by decide +kernel)
  exact (by decide +kernel : ¬ (cross (supp 71 L71) 2953 3).card % 4 =
    2*(cross (supp 71 L71) 2953 2).card % 4) a

def L383 : List ℕ := [2,2,2,3,3,13]
def set383 := supp 383 L383
theorem at383 :
    set383.card = 24 ∧ (cross set383 3361 2).card = 6 ∧
    (cross set383 3361 3).card = 0 ∧ (alone set383 3361).card = 16 ∧
    (unused set383 3361).card = 11 ∧ (leftover set383 3361).card = 0 := by
  decide +kernel

theorem sparseHit : Sol 3361 := by
  by_contra bad
  have m := noSol (q := 383) (N := 936) (L := L383) (by decide : 0 < 3361)
    (by decide) (by decide) (by decide) bad
  have a := balance (complement L383) (by decide) (by decide) m
  obtain ⟨_,b,c,d,e,f⟩ := at383
  change (cross set383 3361 3).card + 2*(alone set383 3361).card =
    2*(cross set383 3361 2).card + 2*(unused set383 3361).card + (leftover set383 3361).card at a
  omega

#check exposed
#print axioms exposed
#print axioms corrected
#print axioms parity2953
#print axioms at383
#print axioms sparseHit
end Moments
