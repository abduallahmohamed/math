import Codes

namespace Counts
open Multiple.Valley

private def Ordered (s t : ℕ × ℕ) : Prop :=
  1 ≤ s.2 ∧ s.1 ≤ s.2 ∧ s.2 ≤ t.2 ∧ s.2 + t.1 ≤ t.2 + s.1

variable {a b c y C Y : ℕ}

/-- Compare two orbits by comparing both the values and their first differences. -/
private theorem follow (ea : 7*a=y+4) (eb : 7*b=Y+4)
    (ec : 6*a=c+5) (eC : 6*b=C+5) (ab : a<b)
    {r s t w : ℕ} (n : ℕ)
    (ini : Ordered (walk c y r s n) (walk C Y t w n)) (i : ℕ) :
    Ordered (walk c y r s (n+i)) (walk C Y t w (n+i)) := by
  induction i with
  | zero => exact ini
  | succ i ih =>
    obtain ⟨u,v,h⟩ : ∃ u v, walk c y r s (n+i) = (u,v) := ⟨_,_,rfl⟩
    obtain ⟨U,V,g⟩ : ∃ U V, walk C Y t w (n+i) = (U,V) := ⟨_,_,rfl⟩
    rw [h,g] at ih
    obtain ⟨vp,uv,vV,inc⟩ : 1≤v ∧ u≤v ∧ v≤V ∧ v+U≤V+u := ih
    have grow : v+(u+2*(v+c)) ≤ 7*y*v := by
      nlinarith only [uv, Nat.mul_le_mul_right v (show 4+2*c ≤ 7*y by omega),
        Nat.mul_le_mul_left c vp]
    have d : 7*y*v + 2*C ≤ 7*Y*v + 2*c := by
      nlinarith only [Nat.mul_le_mul_right v (show 7*y+2*C≤7*Y+2*c by omega),
        mul_le_mul_of_nonneg_right (sub_nonneg.mpr (show (c:ℤ)≤C by omega))
          (sub_nonneg.mpr (show (1:ℤ)≤v by omega))]
    have e : 7*Y*v + 4*V ≤ 7*Y*V + 4*v := by
      nlinarith only [mul_le_mul_of_nonneg_right (sub_nonneg.mpr (show (4:ℤ)≤7*Y by omega))
          (sub_nonneg.mpr (show (v:ℤ)≤V by omega))]
    rw [← Nat.add_assoc,walk,walk,h,g]
    change 1≤7*y*v-(u+2*(v+c)) ∧ v≤7*y*v-(u+2*(v+c)) ∧
      7*y*v-(u+2*(v+c))≤7*Y*V-(U+2*(V+C)) ∧
      7*y*v-(u+2*(v+c))+V≤7*Y*V-(U+2*(V+C))+v
    omega

private theorem strict {d e : Data} {j : ℤ}
    (h : Hit d a j) (g : Hit e b j) (ab : a<b) : d.p<e.p := by
  obtain ⟨_,_,_,_,_,ea,c,i,ec,off,h⟩ := h
  obtain ⟨_,_,_,_,_,eb,C,k,eC,off',g⟩ := g
  have ik : i=k := by omega
  subst k
  have step := @follow a b c d.y C e.y ea eb ec eC ab
  have f : Ordered (walk c d.y 1 a 0) (walk C e.y 1 b 0) := by
    change 1≤a ∧ 1≤a ∧ a≤b ∧ a+1≤b+1
    omega
  have r : Ordered (walk c d.y a 1 1) (walk C e.y b 1 1) := by
    let m := 7*d.y*1-(a+2*(1+c))
    let n := 7*e.y*1-(b+2*(1+C))
    change 1≤m ∧ 1≤m ∧ m≤n ∧ m+1≤n+1
    unfold m n
    omega
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · have l := (step _ f (12*i+1)).2.2.1
    rw [Nat.zero_add] at l
    omega
  · have l := (step _ r (12*i+9)).2.2.1
    rw [show 1+(12*i+9)=12*i+10 by omega] at l
    omega

theorem Hit.parameter {d e : Data} {j : ℤ}
    (h : Hit d a j) (g : Hit e b j) (he : d.p=e.p) : a=b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact (he.not_lt (strict h g lt)).elim
  · exact eq
  · exact (he.symm.not_lt (strict g h gt)).elim

#print axioms Hit.parameter
end Counts
