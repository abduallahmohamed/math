import Moments

/- Counting intersections of translated path starts, identifying signs. -/
namespace Paths
open Finset Moments Joint

private theorem unionLoss {α : Type} [DecidableEq α] (A : ℕ → Finset α) (s : ℕ) :
    ∑ j ∈ range s, (A j).card ≤ ((range s).biUnion A).card +
      ∑ j ∈ range s, ∑ i ∈ range j, (A j ∩ A i).card := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,range_add_one,biUnion_insert]
    have e := card_union_add_card_inter (A n) ((range n).biUnion A)
    rw [inter_biUnion] at e
    have le := card_biUnion_le (s := range n) (t := fun i => A n ∩ A i)
    omega

private theorem rowSum (f : ℕ → ℕ) (s j : ℕ) (lt : j < s) (zero : f 0 = 0) :
    (∑ i ∈ range j, (f (j-i) + f (s-(j-i)))) + (∑ i ∈ range (s-j-1), f (i+1)) =
    (∑ i ∈ range j, f (i+1)) + ∑ i ∈ range s, f i := by
  rw [sum_add_distrib]
  have first : ∑ i ∈ range j, f (j-i) = ∑ i ∈ range j, f (i+1) := by
    refine Eq.trans ?_ (sum_range_reflect (fun i => f (i+1)) j)
    exact sum_congr rfl (fun i hi => by
      have := mem_range.mp hi
      rw [show j-i=j-1-i+1 by omega])
  have next : ∑ i ∈ range j, f (s-(j-i)) = ∑ i ∈ range j, f (s-j+i) := by
    exact sum_congr rfl (fun i hi => by
      have := mem_range.mp hi
      rw [show s-(j-i)=s-j+i by omega])
  have tot := sum_range_add f (s-j) j
  rw [Nat.sub_add_cancel (by omega : j ≤ s)] at tot
  have a := sum_range_succ' f (s-j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s-j),zero,add_zero] at a
  rw [first,next,← a]
  omega

theorem loss (f : ℕ → ℕ) (s : ℕ) (zero : f 0 = 0) :
    (∑ j ∈ range s, ∑ i ∈ range j, (f (j-i) + f (s-(j-i)))) =
      s * ∑ i ∈ range s, f i := by
  let g := fun j => ∑ i ∈ range j, f (i+1)
  apply Nat.add_right_cancel (m := ∑ j ∈ range s, g j)
  calc
    _ = ∑ j ∈ range s, ((∑ i ∈ range j, (f (j-i) + f (s-(j-i)))) + g (s-1-j)) := by
      rw [sum_add_distrib,sum_range_reflect g]
    _ = ∑ j ∈ range s, (g j + ∑ i ∈ range s, f i) := by
      apply sum_congr rfl
      intro j hj
      rw [show s-1-j = s-j-1 by omega]
      exact rowSum f s j (mem_range.mp hj) zero
    _ = _ := by rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,add_comm]

variable {q : ℕ} [Fact q.Prime] {p : ZMod q} {S : Finset (ZMod q)}

def layer (S : Finset (ZMod q)) (p : ZMod q) (i : ℕ) :=
  (S ∪ S.image Neg.neg).image (p^i * ·)

theorem inLayer {i : ℕ} {z : ZMod q} :
    z ∈ layer S p i ↔ ∃ x ∈ S, z = p^i*x ∨ z = -(p^i*x) := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hx with a|a
    · exact ⟨x,a,Or.inl rfl⟩
    obtain ⟨y,b,rfl⟩ := mem_image.mp a
    exact ⟨y,b,Or.inr (mul_neg _ _)⟩
  · rintro ⟨x,hx,rfl|rfl⟩
    · exact mem_image.mpr ⟨x,mem_union_left _ hx,rfl⟩
    exact mem_image.mpr ⟨-x,mem_union_right _ (mem_image_of_mem _ hx),mul_neg _ _⟩

theorem layerSize (pn : p ≠ 0) (miss : Miss (-p) S) {B : Finset (ZMod q)}
    (sub : B ⊆ S) (i : ℕ) : (layer B p i).card = 2*B.card := by
  have d : Disjoint B (B.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,yy,rfl⟩ := mem_image.mp hy
    exact (miss _ (sub yy)).1 (sub hx)
  rw [layer,card_image_of_injOn (fun _ _ _ _ h => mul_left_cancel₀ (pow_ne_zero _ pn) h),
    card_union_of_disjoint d,card_image_of_injOn (fun _ _ _ _ h => neg_injective h),two_mul]

def base (S : Finset (ZMod q)) (p : ZMod q) (s i : ℕ) :=
  if i = 0 then S else cross S p s

theorem baseSub (S : Finset (ZMod q)) (p : ZMod q) (s i : ℕ) : base S p s i ⊆ S := by
  unfold base
  split
  · exact Subset.rfl
  · exact filter_subset _ _

theorem overlap (pn : p ≠ 0) (miss : Miss (-p) S) {s i j : ℕ} (ij : i < j) (js : j < s) :
    (layer (base S p s j) p j ∩ layer (base S p s i) p i).card ≤
    2*(cross S p (j-i)).card + 2*(cross S p (s-(j-i))).card := by
  have sub : layer (base S p s j) p j ∩ layer (base S p s i) p i ⊆
      layer (cross S p (j-i)) p j ∪ layer (cross S p (s-(j-i))) p i := by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    obtain ⟨x,hx,e⟩ := inLayer.mp b
    obtain ⟨y,hy,v⟩ := inLayer.mp a
    have xs := baseSub _ _ _ _ hx
    rw [base,ite_eq_right (by omega : j ≠ 0)] at hy
    obtain ⟨ys,stop⟩ := mem_filter.mp hy
    have eq : p^i*x = p^j*y ∨ p^i*x = -(p^j*y) := by
      rcases e with e|e <;> rcases v with v|v
      · exact Or.inl (e.symm.trans v)
      · exact Or.inr (e.symm.trans v)
      · exact Or.inr (neg_eq_iff_eq_neg.mp (e.symm.trans v))
      · exact Or.inl (neg_inj.mp (e.symm.trans v))
    have pow : p^j*y = p^i*(p^(j-i)*y) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ij.le]
    rw [pow] at eq
    rcases eq with pos|neg
    · have u := mul_left_cancel₀ (pow_ne_zero _ pn) pos
      refine mem_union_right _ (inLayer.mpr ⟨x,mem_filter.mpr ⟨xs,?_⟩,e⟩)
      rw [u,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : j-i ≤ s)]
      exact stop
    · rw [← mul_neg] at neg
      have u := mul_left_cancel₀ (pow_ne_zero _ pn) neg
      exact mem_union_left _ (inLayer.mpr ⟨y,mem_filter.mpr ⟨ys,u ▸ xs⟩,v⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have sm (d : ℕ) : cross S p d ⊆ S := filter_subset _ _
  rw [layerSize pn miss (sm _),layerSize pn miss (sm _)]

#print axioms overlap
end Paths

namespace Paths
open Finset Moments Joint
variable {q : ℕ} [Fact q.Prime] {p : ZMod q} {S : Finset (ZMod q)}

theorem allLengths (pn : p ≠ 0) (miss : Miss (-p) S) (s : ℕ) (hs : 2 ≤ s) :
    2*(S.card+(s-1)*(cross S p s).card) ≤
      q-1 + 2*s*(∑ i ∈ Ico 2 s, (cross S p i).card) := by
  let A := fun i => layer (base S p s i) p i
  let f := fun i => 2*(cross S p i).card
  have zero : cross S p 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact (miss x a).1 (by simpa using b)
  have one : cross S p 1 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact (miss x a).2 (by simpa [neg_mul] using b)
  have init : f 0 = 0 := by simp [f,zero]
  have second : f 1 = 0 := by simp [f,one]
  have sub : (range s).biUnion A ⊆ (univ : Finset (ZMod q)).erase 0 := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,e⟩ := inLayer.mp h
    have a := baseSub _ _ _ _ hx
    have xn : x ≠ 0 := by
      intro u
      subst x
      exact (miss 0 a).1 (by simpa using a)
    have u := mul_ne_zero (pow_ne_zero i pn) xn
    exact mem_erase.mpr ⟨e.elim (fun y => y.symm ▸ u) (fun y => y.symm ▸ neg_ne_zero.mpr u),mem_univ _⟩
  have upper := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at upper
  have total : (∑ i ∈ range s, (A i).card) = 2*(S.card+(s-1)*(cross S p s).card) := by
    have step (i : ℕ) : (A (i+1)).card = 2*(cross S p s).card := by
      change (layer (base S p s (i+1)) p (i+1)).card = _
      rw [layerSize pn miss (baseSub S p s (i+1))]
      simp [base]
    have first : (A 0).card = 2*S.card := by
      change (layer (base S p s 0) p 0).card = _
      rw [layerSize pn miss (baseSub _ _ _ _)]
      simp [base]
    have e := sum_range_succ' (fun i => (A i).card) (s-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at e
    simp only [step,first,sum_const,card_range,smul_eq_mul] at e
    rw [e]
    ring
  have bound : (∑ j ∈ range s, ∑ i ∈ range j, (A j ∩ A i).card) ≤
      ∑ j ∈ range s, ∑ i ∈ range j, (f (j-i)+f (s-(j-i))) := by
    exact sum_le_sum (fun j hj => sum_le_sum (fun i hi =>
      overlap pn miss (mem_range.mp hi) (mem_range.mp hj)))
  rw [loss f s init] at bound
  have rest := sum_range_add_sum_Ico f hs
  have z : ∑ i ∈ range 2, f i = 0 := by simp [sum_range_succ,init,second]
  rw [z,zero_add] at rest
  rw [← rest] at bound
  rw [← total]
  refine (unionLoss A s).trans (Nat.add_le_add upper (bound.trans ?_))
  dsimp [f]
  rw [← Finset.mul_sum]
  exact le_of_eq (by ring)

theorem force {p N : ℕ} {L : List ℕ}
    (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q) (div : L.prod ∣ N)
    (pn : (p : ZMod q) ≠ 0) (s : ℕ) (hs : 2 ≤ s)
    (bad : q-1 + 2*s*(∑ i ∈ Ico 2 s, (cross (supp q L) p i).card) <
      2*((supp q L).card+(s-1)*(cross (supp q L) p s).card)) : Sol p := by
  by_contra h
  exact Nat.not_lt_of_ge (allLengths pn (noSol hp hN row div h) s hs) bad

#check allLengths
#print axioms loss
#print axioms allLengths
#print axioms force
end Paths

namespace Paths
open Finset Joint Moments
local instance : Fact (Nat.Prime 599) := ⟨by decide +kernel⟩
def L599 : List ℕ := [2,3,3,5,11]
def B599 := supp 599 L599
def I599 (s : ℕ) := (cross B599 3361 s).card

theorem counts599 : B599.card = 24 ∧ I599 0 = 0 ∧ I599 2 = 2 ∧ I599 3 = 0 ∧
    I599 23 = 24 ∧ (∑ i ∈ Ico 2 23, I599 i) = 9 := by
  decide +kernel

theorem individual599 (s : ℕ) (h : 2 ≤ s) : I599 s ≤ (s-1)*(299-B599.card) := by
  have le : I599 s ≤ B599.card := card_filter_le _ _
  rw [counts599.1] at le ⊢
  omega

theorem joint599 : Sol 3361 := by
  apply Paths.force (L := L599) (N := 990) (q := 599) (by decide) (by decide)
    (by decide) (by decide) (by decide) 23 (by decide)
  change 599-1 + 2*23*(∑ i ∈ Ico 2 23, I599 i) < 2*(B599.card+(23-1)*I599 23)
  obtain ⟨sz,_,_,_,last,early⟩ := counts599
  rw [sz,last,early]
  decide

#print axioms counts599
#print axioms individual599
#print axioms joint599
end Paths

namespace Paths
open Finset Joint Moments
variable {q : ℕ} [Fact q.Prime]

/-- One prescribed factor guarantees many starts without measuring I_s. -/
theorem factorBound {p N a s : ℕ} {L : List ℕ}
    (hp : 0 < p) (hN : 0 < N) (row : 4*N = p+q) (div : a*L.prod ∣ N)
    (pn : (p : ZMod q) ≠ 0) (hs : 2 ≤ s)
    (loc : (a : ZMod q) = -(p : ZMod q)^s)
    (bad : q-1 + 2*s*(∑ i ∈ Ico 2 s, (cross (supp q (a::L)) p i).card) <
      2*((supp q (a::L)).card+(s-1)*(supp q L).card)) : Sol p := by
  have sub : supp q L ⊆ cross (supp q (a::L)) p s := by
    intro x hx
    refine mem_filter.mpr ⟨mem_union_left _ hx,mem_union_right _ ?_⟩
    exact mem_image.mpr ⟨x,hx,by rw [loc,neg_mul]⟩
  apply Paths.force (L := a::L) hp hN row (by simpa using div) pn s hs
  exact bad.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (card_le_card sub)) _))

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem short19 :
    (supp 19 [127,131]).card = 4 ∧ (supp 19 [131]).card = 2 ∧
    (cross (supp 19 [127,131]) 66529 2).card = 0 ∧
    (cross (supp 19 [127,131]) 66529 3).card = 0 ∧
    (66529 : ZMod 19)^4 ≠ -1 := by decide +kernel

theorem example19 : Sol 66529 := by
  exact factorBound (q := 19) (N := 16637) (a := 127) (s := 4) (L := [131])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#check factorBound
#print axioms factorBound
#print axioms short19
#print axioms example19
end Paths
