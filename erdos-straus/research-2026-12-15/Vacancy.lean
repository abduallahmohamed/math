import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace Vacancy

/-- A walk of s+1 steps whose ends have opposite signs must have
an uncoloured interior point, with at most s starts per uncoloured point. -/
theorem walks {α : Type*} [DecidableEq α] (f : α → α) (inj : Function.Injective f)
    (color : α → ℤ) (empty : Finset α)
    (noJump : ∀ x, color x ≠ 0 → color (f x) ≠ 0 → color (f x) = color x)
    (zeros : ∀ x, color x = 0 → x ∈ empty)
    (s : ℕ) (X : Finset α)
    (start : ∀ x ∈ X, color x ≠ 0)
    (finish : ∀ x ∈ X, color (f^[s+1] x) = -color x) :
    X.card ≤ s * empty.card := by
  induction s generalizing X with
  | zero =>
    have hx : X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x h
      have hn := start x h
      have ht : color (f x) = -color x := finish x h
      have := noJump x hn (by omega)
      omega
    simp [hx]
  | succ s ih =>
    let Y := X.image f
    let Z := Y.filter fun y => color y ≠ 0
    have prior : Z.card ≤ s * empty.card := by
      apply ih
      · intro y hy
        exact (Finset.mem_filter.mp hy).2
      · intro y hy
        obtain ⟨hmem,hn⟩ := Finset.mem_filter.mp hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hmem
        rw [noJump x (start x hx) hn]
        exact finish x hx
    have incl : Y ⊆ Z ∪ empty := by
      intro y hy
      by_cases hc : color y = 0
      · exact Finset.mem_union_right _ (zeros y hc)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,hc⟩)
    have hcard : Y.card = X.card := Finset.card_image_of_injective _ inj
    have hb := (Finset.card_le_card incl).trans (Finset.card_union_le Z empty)
    rw [Nat.succ_mul]
    omega
#print axioms walks
end Vacancy
