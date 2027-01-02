import PrimeCase
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Interval

namespace Multiple.Valley

variable {a b c y w : ℕ}

private theorem outward (bp : 3≤b) (ey : 7*b=y+4) (ec : 6*b=c+5)
    (n : ℕ) (start : (walk c y a w n).1 ≤ (walk c y a w n).2)
    (big : b ≤ (walk c y a w n).2) (i : ℕ) :
    (walk c y a w (n+i)).1 ≤ (walk c y a w (n+i)).2 ∧
      b^(i+1) ≤ (walk c y a w (n+i)).2 := by
  induction i with
  | zero => simpa using And.intro start big
  | succ i ih =>
    obtain ⟨u,v,h⟩ : ∃ u v, walk c y a w (n+i) = (u,v) := ⟨_,_,rfl⟩
    rw [h] at ih
    change u≤v ∧ b^(i+1)≤v at ih
    have vp : 0<v := lt_of_lt_of_le (pow_pos (by omega) _) ih.2
    have key : b*v ≤ 7*y*v-(u+2*(v+c)) := by
      have m := Nat.mul_le_mul_right v (show b+3+2*c≤7*y by omega)
      have e := Nat.mul_le_mul_left c (show 1≤v by omega)
      have l : b*v+(u+2*(v+c)) ≤ 7*y*v := by nlinarith only [m,e,ih.1]
      omega
    rw [← Nat.add_assoc,walk,h]
    exact ⟨(Nat.le_mul_of_pos_left v (by omega : 0<b)).trans key,
      by rw [pow_succ' b (i+1)]; exact (Nat.mul_le_mul_left b ih.2).trans key⟩

/-- Growth along the two admissible sequences j=12i+2 and j=−12i−10. -/
theorem equalityGrowth (bp : 3≤b) (ey : 7*b=y+4) (ec : 6*b=c+5) (i : ℕ) :
    b^(12*i+2) ≤ (walk c y 1 b (12*i+1)).2+c ∧
    b^(12*i+10) ≤ (walk c y b 1 (12*i+10)).2+c := by
  have back : walk c y b 1 1 = (1,36*b-20) := by
    change (1,7*y*1-(b+2*(1+c))) = _
    congr 1
    omega
  have pos := (outward (a:=1) (w:=b) bp ey ec 0
    (by change 1≤b; omega) (by exact le_rfl) (12*i+1)).2
  have neg := (outward (a:=b) (w:=1) bp ey ec 1
    (by rw [back]; dsimp; omega) (by rw [back]; dsimp; omega) (12*i+9)).2
  rw [Nat.zero_add] at pos
  rw [show 1+(12*i+9)=12*i+10 by omega] at neg
  exact ⟨pos.trans (Nat.le_add_right _ _),neg.trans (Nat.le_add_right _ _)⟩

/-- A parameter pair (b,j) other than j=2, ignoring squarefreeness for an upper bound. -/
def Tail (X b : ℕ) (j : ℤ) : Prop :=
  3≤b ∧ j≠2 ∧ ∃ y c i : ℕ, 7*b=y+4 ∧ 6*b=c+5 ∧
    ((j=↑(12*i+2 : ℕ) ∧ (walk c y 1 b (12*i+1)).2+c≤X) ∨
     (j= -↑(12*i+10 : ℕ) ∧ (walk c y b 1 (12*i+10)).2+c≤X))

theorem tailBox {X B : ℕ} {j : ℤ} (cut : X<(B+1)^10) (h : Tail X b j) :
    b≤B ∧ j.natAbs≤Nat.log 3 X := by
  obtain ⟨bp,ne,y,c,i,ey,ec,h⟩ := h
  obtain ⟨forward,back⟩ := equalityGrowth bp ey ec i
  have both : 10≤j.natAbs ∧ b^j.natAbs≤X := by
    rcases h with ⟨rfl,x⟩|⟨rfl,x⟩
    · exact ⟨by omega,forward.trans x⟩
    · exact ⟨by omega,back.trans x⟩
  constructor
  · by_contra! bad
    exact (not_le_of_gt cut) ((Nat.pow_le_pow_left bad 10).trans
      ((Nat.pow_le_pow_right (by omega : 0<b) both.1).trans both.2))
  exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left bp _).trans both.2)

/-- Use B=floor(X^(1/10)). Counts parameter pairs, allowing either sign of the index. -/
theorem tailCount {X B : ℕ} (cut : X<(B+1)^10)
    (S : Finset (ℕ × ℤ)) (h : ∀ z ∈ S, Tail X z.1 z.2) :
    S.card ≤ B*(2*Nat.log 3 X+1) := by
  let L := Nat.log 3 X
  have sub : S ⊆ Finset.Icc 1 B ×ˢ Finset.Icc (-(L:ℤ)) (L:ℤ) := by
    intro z hz
    have bp := (h z hz).1
    have hb := tailBox cut (h z hz)
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    unfold L
    omega
  have bound := Finset.card_le_card sub
  rw [Finset.card_product,Nat.card_Icc,Int.card_Icc,
    show ((L:ℤ)+1- -(L:ℤ)).toNat=2*L+1 by omega,
    show B+1-1=B by omega] at bound
  exact bound

/-- The short row recovers its parameter y exactly from the integer square root. -/
theorem shortRoot (ey : 7*b=y+4) (ec : 6*b=c+5) :
    Nat.sqrt ((walk c y 1 b 1).2+c) = y+1 := by
  rw [PrimeCase.second_term ey ec]
  have lo : y+1≤Nat.sqrt ((y+1)^2+c) := Nat.le_sqrt.mpr (by rw [sq]; omega)
  have hi : Nat.sqrt ((y+1)^2+c)<y+2 := Nat.sqrt_lt.mpr (by nlinarith [show c≤y by omega])
  omega

theorem shortStrict {b' c' y' : ℕ} (ey : 7*b=y+4) (ec : 6*b=c+5)
    (ey' : 7*b'=y'+4) (ec' : 6*b'=c'+5) (lt : y<y') :
    (walk c y 1 b 1).2+c < (walk c' y' 1 b' 1).2+c' := by
  by_contra! h
  have m := Nat.sqrt_le_sqrt h
  rw [shortRoot ey ec,shortRoot ey' ec'] at m
  omega

theorem shortCut {X : ℕ} (ey : 7*b=y+4) (ec : 6*b=c+5) :
    (y+2≤Nat.sqrt X → (walk c y 1 b 1).2+c≤X) ∧
    ((walk c y 1 b 1).2+c≤X → y+1≤Nat.sqrt X) := by
  constructor
  · intro h
    by_contra! bad
    have m := Nat.sqrt_le_sqrt bad.le
    rw [shortRoot ey ec] at m
    omega
  · intro h
    rw [← shortRoot ey ec]
    exact Nat.sqrt_le_sqrt h

#print axioms equalityGrowth
#print axioms tailCount
#print axioms shortRoot
#print axioms shortStrict
#print axioms shortCut
end Multiple.Valley
