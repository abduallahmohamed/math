import EqualityRow
import DensityDefs
import Growth

namespace Counts
open Multiple.Valley Finset

private theorem shortWitness (X y : ℕ) (hy : y%84=17) (sf : Squarefree y)
    (cut : y≤Nat.sqrt X-2) :
    ∃ d : Data, EqualityRow d ∧ d.p≤X ∧ Nat.sqrt d.p=y+1 := by
  let b := (y+4)/7
  let c := 6*b-5
  let x := (walk c y 1 b 1).2
  let p := x+c
  let R := x/4
  have ey : 7*b=y+4 := by unfold b; omega
  have ec : 6*b=c+5 := by unfold c; omega
  have mark : Marked p R y c := (equality_family hy sf 0).1
  obtain ⟨big,pp,rp,pc,kc,_,_,n,m,z,np,le,zp,cop,eq,line,add,nm,gcd⟩ := mark
  refine ⟨⟨p,n,m,z,7*R,y,R⟩,⟨?_,y,c,?_,pc,kc⟩,
    (shortCut ey ec).1 (by omega),shortRoot ey ec⟩
  · exact ⟨big,pp,np,le,zp,cop,eq,line,nm.trans (mul_comm _ _),add,rp,dvd_mul_left _ _⟩
  · change IntegralGap.Kernel (Nat.gcd (Nat.gcd n m) (p*z)) y
    rw [gcd]
    exact ⟨by omega,sf,1,Or.inl (by simp)⟩

/-- The short orbit recovers its parameter from the input alone, so the lower
bound applies to distinct inputs as well as marked rows. -/
theorem shortLower (X : ℕ) :
    ∃ S : Finset Data, (∀ d∈S, EqualityRow d ∧ d.p≤X) ∧
      Density.count (Nat.sqrt X-2) ≤ (S.image Data.p).card := by
  let Y := (range (Nat.sqrt X-2+1)).filter (fun y => y%84=17 ∧ Squarefree y)
  have h : ∀ y : ↥Y, ∃ d : Data, EqualityRow d ∧ d.p≤X ∧ Nat.sqrt d.p=y.val+1 := by
    intro y
    obtain ⟨a,b,c⟩ := mem_filter.mp y.property
    exact shortWitness X _ b c (Nat.le_of_lt_succ (mem_range.mp a))
  choose f hf using h
  let S := Y.attach.image f
  refine ⟨S,?_,?_⟩
  · intro d hd
    obtain ⟨y,_,rfl⟩ := mem_image.mp hd
    exact ⟨(hf y).1,(hf y).2.1⟩
  · have sub : Y ⊆ (S.image Data.p).image (fun p => Nat.sqrt p-1) := by
      intro y hy
      let u : ↥Y := ⟨y,hy⟩
      have mem : f u ∈ S := mem_image_of_mem f (mem_attach _ u)
      refine mem_image.mpr ⟨(f u).p,mem_image_of_mem Data.p mem,?_⟩
      rw [(hf u).2.2]
      rfl
    exact (card_le_card sub).trans card_image_le

#print axioms shortLower
end Counts
