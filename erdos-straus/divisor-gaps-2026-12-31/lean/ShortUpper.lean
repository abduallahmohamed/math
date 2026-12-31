import Codes
import DensityDefs
import TailBound

namespace Counts
open Finset Multiple.Valley

private theorem hitShort {d : Data} {b X : ℕ} (h : Hit d b 2) (p : d.p≤X) :
    7*b-4 ≤ X.sqrt ∧ (7*b-4)%84=17 ∧ Squarefree (7*b-4) := by
  obtain ⟨_,_,sf,ym,_,ey,c,i,ec,off,alt⟩ := h
  rw [show 7*b-4=d.y by omega]
  refine ⟨?_,ym,sf⟩
  rcases alt with ⟨j,h⟩|⟨j,h⟩
  · have zero : i=0 := by omega
    subst i
    have bound := (shortCut ey ec (X:=X)).2 (by rw [show 12*0+1=1 by decide] at h; rw [h,off]; exact p)
    omega
  · omega

private theorem hitTail {d : Data} {b X : ℕ} {j : ℤ} (h : Hit d b j) (p : d.p≤X)
    (ne : j ≠ 2) : 3≤b ∧ 10≤j.natAbs ∧ b^j.natAbs≤X := by
  obtain ⟨bl,g⟩ := h.growth
  refine ⟨bl,?_,g.trans p⟩
  obtain ⟨_,_,_,_,_,_,_,i,_,_,alt⟩ := h
  omega

/-- The shortest orbit contributes at most one row per squarefree parameter.
All other indices have absolute value at least ten. -/
theorem shortUpper :
    ∃ A:ℝ, 0<A ∧ ∀ X:ℕ, 1≤X → ∀ S:Finset Data,
      (∀ d∈S, EqualityRow d ∧ d.p≤X) →
      (S.card:ℝ) ≤ Density.count (Nat.sqrt X) + A*(X:ℝ)^((1:ℝ)/4) := by
  obtain ⟨A,ap,bound⟩ := tailBound 10 (by decide) (1/4) (by norm_num)
  refine ⟨A,ap,?_⟩
  intro X xp S hs
  have code : ∀ d : ↥S, ∃ t : ℕ × ℤ, Hit d.val t.1 t.2 :=
    fun d => encode (Or.inl (hs d.val d.property).1)
  choose f hf using code
  let T := S.attach.image f
  have tc : T.card=S.card := by
    have inj : Function.Injective f := by
      intro d e h
      have hit := hf d
      rw [h] at hit
      exact Subtype.ext (hit.unique (hf e))
    exact (card_image_of_injective _ inj).trans card_attach
  have ht : ∀ t ∈ T, ∃ d, Hit d t.1 t.2 ∧ d.p≤X := by
    intro t h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact ⟨d.val,hf d,(hs d.val d.property).2⟩
  let U := T.filter (fun t => t.2=2)
  let V := T.filter (fun t => t.2≠2)
  have sz : U.card+V.card=S.card := (card_filter_add_card_filter_not (fun t : ℕ × ℤ => t.2=2)).trans tc
  have small : U.card ≤ Density.count X.sqrt := by
    unfold Density.count
    refine card_le_card_of_injOn (fun t => 7*t.1-4) ?_ ?_
    · intro t h
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨d,hit,p⟩ := ht t a
      rw [b] at hit
      obtain ⟨le,modn,sf⟩ := hitShort hit p
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),modn,sf⟩
    · intro t h u k e
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨a',b'⟩ := mem_filter.mp k
      obtain ⟨d,hit,_⟩ := ht t a
      obtain ⟨d',hit',_⟩ := ht u a'
      have l := hit.growth.1
      have l' := hit'.growth.1
      apply Prod.ext <;> dsimp at e <;> omega
  have big := bound X xp V (by
    intro t h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨d,hit,p⟩ := ht t a
    exact hitTail hit p b)
  rw [← sz,Nat.cast_add]
  exact add_le_add (by exact_mod_cast small) big

#print axioms shortUpper
end Counts
