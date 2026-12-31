import Saturation

namespace Deficit
open Finset Joint Moments Saturation
variable {q : ℕ} [Fact q.Prime] {p : ZMod q} {S : Finset (ZMod q)}

def escape (S : Finset (ZMod q)) (p : ZMod q) :=
  S.filter (fun x => p*x ∉ S ∧ -(p*x) ∉ S)

def gain (S : Finset (ZMod q)) (p : ZMod q) := (expand S p).card - S.card

theorem decreasing (S : Finset (ZMod q)) (p : ZMod q) :
    gain (expand S p) p ≤ gain S p := by
  have sub (B : Finset (ZMod q)) : B ⊆ expand B p := subset_union_left
  have le : expand (expand S p) p \ expand S p ⊆ (expand S p \ S).image (p*·) := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp a).resolve_left b)
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun h =>
      b (mem_union_right _ (mem_image_of_mem _ h))⟩,rfl⟩
  have bound := (card_le_card le).trans card_image_le
  rwa [card_sdiff_of_subset (sub _),card_sdiff_of_subset (sub _)] at bound

theorem charge (pn : p ≠ 0) (anti : ∀ x ∈ S, -x ∉ S) :
    (cross S p 1).card + (escape S p).card ≤ gain S p ∧
    2*(S.card+(escape S p).card) ≤ q-1 := by
  let C := cross S p 1
  let E := escape S p
  have incl : C ∪ E ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have neg (x : ZMod q) (hx : x ∈ C) : -(p*x) ∈ S := by
    simpa using (mem_filter.mp hx).2
  have dis : Disjoint C E := disjoint_left.mpr fun x a b => (mem_filter.mp b).2.2 (neg x a)
  have missing : Disjoint S ((C ∪ E).image (p*·)) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hx with h|h
    · exact anti _ hy (neg x h)
    exact (mem_filter.mp h).2.1 hy
  have inj : Function.Injective (fun x => p*x) := fun _ _ h => mul_left_cancel₀ pn h
  constructor
  · have le := card_le_card (union_subset_union (Subset.rfl : S ⊆ S) (image_mono (p*·) incl))
    rw [card_union_of_disjoint missing,card_image_of_injective _ inj,card_union_of_disjoint dis] at le
    change S.card + (C.card+E.card) ≤ (expand S p).card at le
    change C.card + E.card ≤ (expand S p).card - S.card
    omega
  · have bad : ∀ x ∈ S ∪ E.image (p*·), -x ∉ S ∪ E.image (p*·) := by
      intro x hx hy
      rcases mem_union.mp hx with u|u
      · rcases mem_union.mp hy with v|v
        · exact anti x u v
        obtain ⟨z,hz,e⟩ := mem_image.mp v
        exact (mem_filter.mp hz).2.2 (by rw [e,neg_neg]; exact u)
      obtain ⟨y,hy',rfl⟩ := mem_image.mp u
      rcases mem_union.mp hy with v|v
      · exact (mem_filter.mp hy').2.2 v
      obtain ⟨z,hz,e⟩ := mem_image.mp v
      rw [← mul_neg] at e
      exact anti y (mem_filter.mp hy').1 ((inj e) ▸ (mem_filter.mp hz).1)
    have cap := half bad
    have d : Disjoint S (E.image (p*·)) :=
      missing.mono_right (image_mono _ subset_union_right)
    rwa [card_union_of_disjoint d,card_image_of_injective _ inj] at cap

def tower (S : Finset (ZMod q)) (p : ZMod q) : ℕ → Finset (ZMod q)
  | 0 => S
  | r+1 => tower (expand S p) p r

/-- Record all the exits from the final expansion, including their cost
at every preceding level. -/
theorem layers (pn : p ≠ 0) {r : ℕ} (ok : Quiet S p (r+1)) :
    ∃ U : Finset (ZMod q), U = tower S p r ∧ (∀ x ∈ U, -x ∉ U) ∧
      (cross U p 1).card = (cross S p (r+1)).card ∧ gain U p ≤ gain S p ∧
      S.card + r * gain U p ≤ U.card := by
  induction r generalizing S with
  | zero =>
    refine ⟨S,rfl,fun x hx => ?_,rfl,le_rfl,by simp⟩
    simpa using ok 0 (by decide) x hx
  | succ r ih =>
    obtain ⟨U,e,anti,eq,hg,card⟩ := ih (nextQuiet pn ok)
    have move : (cross (expand S p) p (r+1)).card = (cross S p (r+1+1)).card := by
      rw [advance pn ok (by omega : r+1 < r+1+1),card_image_of_injective _
        (fun _ _ h => mul_left_cancel₀ pn h)]
    have le := hg.trans (decreasing S p)
    refine ⟨U,e,anti,eq.trans move,le,?_⟩
    have sub := card_le_card (show S ⊆ expand S p from subset_union_left)
    rw [Nat.add_mul,one_mul]
    change gain U p ≤ (expand S p).card - S.card at le
    omega

variable {M r : ℕ}

/-- Either the signed set closes at a size producing the required sign,
or each exit uses at least r+1 positions of capacity. -/
theorem alternative (pn : p ≠ 0) (hm : q-1 = 2*M) (ok : Quiet S p (r+1)) :
    (∃ l, S.card + r*(cross S p (r+1)).card ≤ l ∧ l ≤ M ∧
      p^l = (-1 : ZMod q)^(cross S p (r+1)).card) ∨
    (∃ U : Finset (ZMod q), U = tower S p r ∧ (escape U p).Nonempty ∧
      S.card + r*(cross S p (r+1)).card + (r+1)*(escape U p).card ≤ M ∧
      U.card + (escape U p).card ≤ M ∧
      S.card + r*((cross S p (r+1)).card + (escape U p).card) ≤ U.card ∧
      gain U p ≤ gain S p ∧ (cross U p 1).card = (cross S p (r+1)).card) := by
  obtain ⟨U,e,anti,eq,hg,card⟩ := layers pn ok
  obtain ⟨bound,cap⟩ := charge pn anti
  rw [eq] at bound
  have lb := (Nat.add_le_add_left (Nat.mul_le_mul_left r bound) S.card).trans card
  by_cases ne : (escape U p).Nonempty
  · right
    refine ⟨U,e,ne,?_,by omega,lb,hg,eq⟩
    rw [Nat.mul_add] at lb
    rw [Nat.add_mul,one_mul]
    omega
  · have cl : ∀ x ∈ U, p*x ∈ U ∨ -(p*x) ∈ U := by
      intro x hx
      by_contra! h
      exact ne ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
    left
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,add_zero] at lb
    exact ⟨U.card,lb,by omega,by rw [← eq]; exact signedProduct pn anti cl⟩

theorem absentPower (pn : p ≠ 0) (hm : q-1 = 2*M) {l k : ℕ}
    (hi : l ≤ M) (sign : p^l = (-1 : ZMod q)^k) (wrong : p^M ≠ (-1 : ZMod q)^k) :
    p^(M-l) = -1 := by
    have sqr : (p^(M-l))^2 = 1 := by
      have e := ZMod.pow_card_sub_one_eq_one pn
      rw [hm,show 2*M = l*2 + (M-l)*2 by omega,pow_add,pow_mul,pow_mul,sign,
        ← pow_mul,mul_comm _ 2,pow_mul,neg_sq,one_pow,one_pow,one_mul] at e
      exact e
    have neg : p^(M-l) = -1 := by
      have eq : (p^(M-l)-1)*(p^(M-l)+1) = 0 := by
        rw [show (p^(M-l)-1)*(p^(M-l)+1) = (p^(M-l))^2-1 by ring,sqr,sub_self]
      rcases mul_eq_zero.mp eq with a|a
      · apply False.elim
        apply wrong
        calc
          p^M = p^(M-l)*p^l := by rw [← pow_add,Nat.sub_add_cancel hi]
          _ = _ := by rw [sub_eq_zero.mp a,one_mul,sign]
      exact eq_neg_of_add_eq_zero_left a
    exact neg

theorem linear (pn : p ≠ 0) (hm : q-1 = 2*M) (ne : S.Nonempty)
    (ok : Quiet S p (r+1)) (wrong : p^M ≠ (-1 : ZMod q)^(cross S p (r+1)).card) :
    S.card + r*(cross S p (r+1)).card + (r+1) ≤ M := by
  rcases alternative pn hm ok with ⟨l,lo,hi,sign⟩|⟨U,_,h,le,_⟩
  · have neg := absentPower pn hm hi sign wrong
    by_contra! small
    obtain ⟨x,hx⟩ := ne
    exact ok (M-l) (by omega) x hx (by simp [neg,hx])
  have a := Nat.mul_le_mul_left (r+1) (show 1 ≤ (escape U p).card from card_pos.mpr h)
  rw [mul_one] at a
  omega

#check linear
#print axioms decreasing
#print axioms charge
#print axioms layers
#print axioms alternative
#print axioms linear
end Deficit

namespace Deficit
open Finset Joint Moments Saturation
variable {q : ℕ} [Fact q.Prime]

theorem force {p N M r : ℕ} {B : List ℕ}
    (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q) (div : B.prod ∣ N)
    (pn : (p : ZMod q) ≠ 0) (hm : q-1 = 2*M)
    (quiet : ∀ i ∈ Ico 2 (r+1), cross (supp q B) p i = ∅)
    (big : M < (supp q B).card + r*(cross (supp q B) p (r+1)).card + (r+1))
    (wrong : (p : ZMod q)^M ≠ (-1 : ZMod q)^(cross (supp q B) p (r+1)).card) :
    Sol p := by
  by_contra fail
  have miss := noSol hp hN row div fail
  refine (Nat.not_le.mpr big) (linear pn hm ⟨1,one_mem_supp B⟩ ?_ wrong)
  intro i hi x hx h
  by_cases iz : i = 0
  · exact (miss x hx).1 (by simpa [iz] using h)
  by_cases io : i = 1
  · exact (miss x hx).2 (by simpa [io,neg_mul] using h)
  have c : x ∈ cross (supp q B) p i := mem_filter.mpr ⟨hx,h⟩
  rw [quiet i (mem_Ico.mpr ⟨by omega,hi⟩)] at c
  exact notMem_empty _ c

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

theorem at43 : Sol 51577 := by
  exact force (q := 43) (N := 12905) (B := [5,29,89]) (M := 21) (r := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sharp47 :
    4*[71,181].prod = (51357:ℕ)+47 ∧
    (∀ i ∈ range 7, cross (supp 47 [71,181]) 51357 i = ∅) ∧
    (supp 47 [71,181]).card = 4 ∧ (cross (supp 47 [71,181]) 51357 7).card = 2 ∧
    (51357 : ZMod 47)^23 ≠ (-1)^2 ∧ 4+6*2+7 = (23:ℕ) := by decide +kernel

#check force
#print axioms absentPower
#print axioms force
#print axioms at43
#print axioms sharp47
end Deficit
