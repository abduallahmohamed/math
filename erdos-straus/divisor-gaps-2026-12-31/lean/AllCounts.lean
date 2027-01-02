import CountFinal
import WindowFinal
import RareRows
import Rare

namespace Counts
theorem rareCount : ∃ C:ℝ, 0<C ∧ ∀ X:ℝ, 1≤X →
    (exceptions X).Finite ∧ ((exceptions X).ncard:ℝ)≤C*X^((1:ℝ)/20) :=
  rareRows Rare.bound

#print axioms equalityCount
#print axioms rareCount
#print axioms Window.realBound
end Counts
namespace Counts
def primeEqualities (X : ℝ) : Set Data :=
  {d | Valid d ∧ d.p.Prime ∧ (d.p:ℝ)≤X ∧ ∃ c v, 4*d.R+c=d.p ∧
    Offset.Least d.p v ∧ 6*v=7*c+11}

theorem primeEquality_bad (X : ℝ) : primeEqualities X ⊆ exceptions X := by
  rintro d ⟨h,hp,px,c,v,off,lv,eq⟩
  have small := (Multiple.allowed h.pp lv.2.2.1).1
  exact ⟨⟨h,hp,c,v,off,lv,by omega⟩,px⟩

theorem primeEqualityCount : ∃ C:ℝ, 0<C ∧ ∀ X:ℝ, 1≤X →
    (primeEqualities X).Finite ∧ ((primeEqualities X).ncard:ℝ)≤C*X^((1:ℝ)/20) := by
  obtain ⟨C,cp,h⟩ := rareRows Rare.bound
  refine ⟨C,cp,?_⟩
  intro X hx
  obtain ⟨fin,up⟩ := h X hx
  exact ⟨fin.subset (primeEquality_bad X),
    le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard (primeEquality_bad X) fin)) up⟩
#print axioms primeEqualityCount
end Counts
