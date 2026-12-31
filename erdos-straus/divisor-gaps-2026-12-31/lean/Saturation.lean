import Paths

namespace Saturation
open Finset Joint Moments
variable {q : ℕ} [Fact q.Prime] {p : ZMod q} {S : Finset (ZMod q)}

def expand (S : Finset (ZMod q)) (p : ZMod q) := S ∪ S.image (p*·)
def Quiet (S : Finset (ZMod q)) (p : ZMod q) (s : ℕ) :=
  ∀ i < s, ∀ x ∈ S, -(p^i*x) ∉ S

theorem advance (pn : p ≠ 0) {s : ℕ} (ok : Quiet S p (s+2))
    {i : ℕ} (lt : i < s+2) :
    cross (expand S p) p i = (cross S p (i+1)).image (p*·) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    rcases mem_union.mp hx with u|u
    · rcases mem_union.mp hy with v|v
      · exact False.elim (ok i lt x u v)
      obtain ⟨z,hz,e⟩ := mem_image.mp v
      cases i with
      | zero =>
        have a : -(p^1*z) = x := by simpa using congrArg Neg.neg e
        exact False.elim (ok 1 (by omega) z hz (a.symm ▸ u))
      | succ i =>
        rw [pow_succ',mul_assoc,← mul_neg] at e
        exact False.elim (ok i (by omega) x u ((mul_left_cancel₀ pn e) ▸ hz))
    obtain ⟨z,hz,rfl⟩ := mem_image.mp u
    rcases mem_union.mp hy with v|v
    · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rwa [pow_succ,mul_assoc]⟩,rfl⟩
    obtain ⟨y,hy,e⟩ := mem_image.mp v
    rw [mul_left_comm,← mul_neg] at e
    exact False.elim (ok i lt z hz ((mul_left_cancel₀ pn e) ▸ hy))
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hz
    rw [pow_succ,mul_assoc] at v
    exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ u),mem_union_left _ v⟩

theorem grow (pn : p ≠ 0) {s : ℕ} (ok : Quiet S p (s+2)) :
    S.card + (cross S p (s+2)).card ≤ (expand S p).card ∧
    (s = 0 → (expand S p).card ≤ S.card + (cross S p (s+2)).card →
      ∀ x ∈ expand S p, p*x ∈ expand S p ∨ -(p*x) ∈ expand S p) := by
  let C := cross S p (s+2)
  have inc : S ∪ C.image (p*·) ⊆ expand S p :=
    union_subset_union Subset.rfl (image_mono _ (filter_subset _ _))
  have dis : Disjoint S (C.image (p*·)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have e := (mem_filter.mp hz).2
    rw [pow_succ,mul_assoc] at e
    exact ok (s+1) (by omega) _ hx e
  have h : (S ∪ C.image (p*·)).card = S.card+C.card := by
    rw [card_union_of_disjoint dis,card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel₀ pn e)]
  refine ⟨h.symm.le.trans (card_le_card inc),?_⟩
  intro zero small x hx
  have eq := eq_of_subset_of_card_le inc (small.trans h.symm.le)
  rw [← eq] at hx
  rcases mem_union.mp hx with a|a
  · exact Or.inl (mem_union_right _ (mem_image_of_mem _ a))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp a
  have stop := (mem_filter.mp hy).2
  -- A tight last expansion at length two closes the signed set.
  subst s
  exact Or.inr (mem_union_left _ (by simpa [sq,mul_assoc] using stop))

theorem signedProduct (pn : p ≠ 0) (anti : ∀ x ∈ S, -x ∉ S)
    (cl : ∀ x ∈ S, p*x ∈ S ∨ -(p*x) ∈ S) :
    p^S.card = (-1 : ZMod q)^(cross S p 1).card := by
  let f := fun x : ZMod q => (if -(p*x) ∈ S then (-1 : ZMod q) else 1)*(p*x)
  have im : S.image f = S := by
    have inc : S.image f ⊆ S := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      unfold f
      split
      · simpa
      · rename_i h
        simpa using (cl x hx).resolve_right h
    have inj : Set.InjOn f (↑S : Set (ZMod q)) := by
      intro x hx y hy e
      unfold f at e
      split at e <;> split at e <;> simp only [neg_one_mul,one_mul,neg_inj] at e
      · exact mul_left_cancel₀ pn e
      · rw [← mul_neg] at e
        exact False.elim (anti x hx ((mul_left_cancel₀ pn e).symm ▸ hy))
      · rw [← mul_neg] at e
        exact False.elim (anti y hy ((mul_left_cancel₀ pn e) ▸ hx))
      exact mul_left_cancel₀ pn e
    exact eq_of_subset_of_card_le inc (card_image_of_injOn inj).symm.le
  have inj : Set.InjOn f (↑S : Set (ZMod q)) := by
    apply card_image_iff.mp
    rw [im]
  have prodEq : (∏ x ∈ S, f x) = ∏ x ∈ S, x := by
    simpa only [im] using (prod_image (f := fun x => x) inj).symm
  have nz : (∏ x ∈ S, x) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro x hx h
    exact anti x hx (by simpa [h] using hx)
  unfold f at prodEq
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,prod_const,prod_const,← mul_assoc] at prodEq
  have eq : (-1 : ZMod q)^(cross S p 1).card * p^S.card = 1 := by
    apply mul_right_cancel₀ nz
    simpa [cross] using prodEq
  apply mul_left_cancel₀ (pow_ne_zero (cross S p 1).card (neg_ne_zero.mpr (one_ne_zero : (1:ZMod q) ≠ 0)))
  rw [eq,← mul_pow,neg_one_mul,neg_neg,one_pow]

theorem half (anti : ∀ x ∈ S, -x ∉ S) : 2*S.card ≤ q-1 := by
  have m : Miss (-1) S := fun x hx => ⟨anti x hx,by simpa using anti x hx⟩
  have inc : Paths.layer S 1 0 ⊆ (univ : Finset (ZMod q)).erase 0 := by
    intro z hz
    obtain ⟨x,hx,h⟩ := Paths.inLayer.mp hz
    have nz : x ≠ 0 := by
      intro h
      exact anti x hx (by simpa [h] using hx)
    exact mem_erase.mpr ⟨by rcases h with rfl|rfl <;> simp [nz],mem_univ _⟩
  have h := card_le_card inc
  rwa [Paths.layerSize one_ne_zero m Subset.rfl,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card] at h

theorem full (pn : p ≠ 0) (anti : ∀ x ∈ S, -x ∉ S) (big : q-1 ≤ 2*S.card) :
    ∀ x ∈ S, p*x ∈ S ∨ -(p*x) ∈ S := by
  intro x hx
  by_contra! h
  have h' : ∀ y ∈ insert (p*x) S, -y ∉ insert (p*x) S := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · intro bad
      rcases mem_insert.mp bad with eq|no
      · rw [← mul_neg] at eq
        exact anti x hx (by rwa [mul_left_cancel₀ pn eq])
      exact h.2 no
    intro bad
    rcases mem_insert.mp bad with eq|no
    · exact h.2 (by rwa [← eq,neg_neg])
    exact anti y hy no
  have le := half h'
  rw [card_insert_of_notMem h.1] at le
  omega

theorem nextQuiet (pn : p ≠ 0) {s : ℕ} (ok : Quiet S p (s+2)) :
    Quiet (expand S p) p (s+1) := by
  intro i hi x hx hy
  have h : x ∈ cross (expand S p) p i := mem_filter.mpr ⟨hx,hy⟩
  rw [advance pn ok (by omega : i < s+2)] at h
  obtain ⟨y,hy,_⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := mem_filter.mp hy
  exact ok _ (by omega : i+1 < s+2) _ a b

theorem parity (pn : p ≠ 0) (ne : S.Nonempty)
    {M : ℕ} (hm : q-1 = 2*M) {s : ℕ} (ok : Quiet S p (s+2))
    (large : M ≤ S.card + (s+1)*(cross S p (s+2)).card + 1) :
    p^M = (-1 : ZMod q)^(cross S p (s+2)).card := by
  induction s generalizing S with
  | succ s ih =>
    have g := (grow pn ok).1
    have move : (cross (expand S p) p (s+2)).card = (cross S p (s+1+2)).card := by
      rw [advance pn ok (by omega : s+2 < s+1+2),
        card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel₀ pn e)]
    rw [← move]
    apply ih (ne.mono (show S ⊆ expand S p from subset_union_left)) (nextQuiet pn ok)
    rw [move]
    rw [Nat.add_mul (s+1),one_mul] at large
    omega
  | zero =>
    have anti : ∀ x ∈ expand S p, -x ∉ expand S p := by
      intro x hx
      simpa using nextQuiet pn ok 0 (by decide) x hx
    have move : (cross (expand S p) p 1).card = (cross S p 2).card := by
      rw [advance pn ok (by decide : 1 < 0+2),
        card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel₀ pn e)]
    simp only [Nat.zero_add,one_mul] at large ⊢
    rw [← move]
    have h := half anti
    obtain ⟨le,closed⟩ := grow pn ok
    rw [Nat.zero_add 2] at le closed
    by_cases eq : (expand S p).card = M
    · rw [← eq]
      exact signedProduct pn anti (full pn anti (by omega))
    have sign := signedProduct pn anti (closed rfl (by omega))
    have fermat := ZMod.pow_card_sub_one_eq_one pn
    have hq : q-1 = 2 + (expand S p).card*2 := by omega
    rw [hq,pow_add,pow_mul,sign,← pow_mul,mul_comm _ 2,pow_mul,
        neg_sq,one_pow,one_pow,mul_one] at fermat
    have pone : p = 1 := by
      have e : (p-1)*(p+1) = 0 := by rw [show (p-1)*(p+1) = p^2-1 by ring,fermat,sub_self]
      rcases mul_eq_zero.mp e with a|a
      · exact sub_eq_zero.mp a
      obtain ⟨x,hx⟩ := ne
      exact False.elim (ok 1 (by decide) x hx (by simp [eq_neg_of_add_eq_zero_left a,hx]))
    rw [← sign,pone,one_pow,one_pow]

#check parity
#print axioms advance
#print axioms grow
#print axioms signedProduct
#print axioms parity
end Saturation

namespace Saturation
open Finset Joint Moments
variable {q : ℕ} [Fact q.Prime]

theorem force {p N M s : ℕ} {B : List ℕ}
    (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q) (div : B.prod ∣ N)
    (pn : (p : ZMod q) ≠ 0) (hm : q-1 = 2*M)
    (quiet : ∀ i ∈ Ico 2 (s+2), cross (supp q B) p i = ∅)
    (big : M ≤ (supp q B).card + (s+1)*(cross (supp q B) p (s+2)).card + 1)
    (wrong : (p : ZMod q)^M ≠ (-1 : ZMod q)^(cross (supp q B) p (s+2)).card) :
    Sol p := by
  by_contra fail
  have miss := noSol hp hN row div fail
  apply wrong
  refine parity pn ⟨1,one_mem_supp B⟩ hm ?_ big
  intro i hi x hx h
  by_cases iz : i = 0
  · exact (miss x hx).1 (by simpa [iz] using h)
  by_cases io : i = 1
  · exact (miss x hx).2 (by simpa [io,neg_mul] using h)
  have c : x ∈ cross (supp q B) p i := mem_filter.mpr ⟨hx,h⟩
  rw [quiet i (mem_Ico.mpr ⟨by omega,hi⟩)] at c
  exact notMem_empty _ c

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
theorem at19 : Sol 1997 := by
  exact force (q := 19) (N := 504) (B := [2,2,7]) (M := 9) (s := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#check force
#print axioms force
#print axioms at19
end Saturation
