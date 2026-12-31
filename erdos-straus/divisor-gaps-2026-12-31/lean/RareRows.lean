import Codes
import RareCore
import TailBound
import Mathlib.Data.Set.Card
namespace Counts
open Multiple.Valley
variable {d : Data} {b X : ℕ} {j : ℤ}

theorem smallIndex (bad : Bad d) (px : d.p≤X) (hit : Hit d b j) (sm : j.natAbs < 22) :
    (j=14 ∨ j= -10) ∧ 3≤b ∧ b%4=3 ∧ ∃ y c p v:ℕ, 7*b=y+4 ∧ 6*b=c+5 ∧
      p.Prime ∧ p%24=1 ∧ Offset.Least p v ∧ b<v ∧ p≤X ∧
      (p=(walk c y 1 b 13).2+c ∨ p=(walk c y b 1 10).2+c) := by
  obtain ⟨_,hp,c,v,off,lv,bv⟩ := bad
  obtain ⟨h,_,_,_,bm,ey,c',i,ec,of',hit⟩ := hit
  have cc : c'=c := by omega
  subst c'
  have ok : d.p ≠ (walk c d.y 1 b 1).2+c := by
    obtain ⟨_,y',b',nm,_,_,_,by',bc',_,_,no⟩ := PrimeCase.exceptionalFromTriple hp h.pp lv
      h.np (h.np.trans_le h.le) h.zp h.le
      (hp.coprime_iff_not_dvd.mp (h.cop.of_dvd_right (dvd_mul_right _ _)))
      (hp.coprime_iff_not_dvd.mp (h.cop.of_dvd_right (dvd_mul_left _ _)))
      h.eq h.line h.div off bv
    have hy : y'=d.y := Nat.eq_of_mul_eq_mul_left h.zp (nm.symm.trans h.nm)
    have hb : b'=b := by omega
    rwa [hy,hb] at no
  have special : (j=14 ∧ d.p=(walk c d.y 1 b 13).2+c) ∨
      (j= -10 ∧ d.p=(walk c d.y b 1 10).2+c) := by
    rcases hit with ⟨hj,e⟩|⟨hj,e⟩
    · have ii : i=1 := by
        by_contra ne
        have zi : i=0 := by omega
        subst i
        change (walk c d.y 1 b 1).2=4*d.R at e
        omega
      subst i
      change (walk c d.y 1 b 13).2=4*d.R at e
      exact Or.inl ⟨by omega,by omega⟩
    · have ii : i=0 := by omega
      subst i
      change (walk c d.y b 1 10).2=4*d.R at e
      exact Or.inr ⟨by omega,by omega⟩
  exact ⟨by omega,by omega,by omega,d.y,c,d.p,v,ey,ec,hp,h.pp,lv,by omega,px,by omega⟩

def exceptions (X : ℝ) : Set Data := {d | Bad d ∧ (d.p:ℝ)≤X}

theorem rareRows (rare : Rare.Conclusion) : ∃ C:ℝ, 0<C ∧ ∀ X:ℝ, 1≤X →
    (exceptions X).Finite ∧ ((exceptions X).ncard:ℝ)≤C*X^((1:ℝ)/20) := by
  classical
  obtain ⟨A,ap,tail⟩ := tailBound 22 (by decide) (1/20) (by norm_num)
  obtain ⟨B,bp,main⟩ := rare
  refine ⟨A+2*B,by positivity,?_⟩
  intro X xp
  have xf : 1≤⌊X⌋₊ := Nat.le_floor (by simpa using xp)
  have cut (S:Finset Data) (hs : (↑S:Set Data) ⊆ exceptions X) :
      (S.card:ℝ) ≤ (A+2*B)*X^((1:ℝ)/20) := by
    have cod : ∀ d:Data, ∃ t:ℕ × ℤ, d∈S → Hit d t.1 t.2 := by
      intro d
      by_cases e : d∈S
      · obtain ⟨t,h⟩ := encode (.inr (hs e).1)
        exact ⟨t,fun _ => h⟩
      exact ⟨(0,0),fun h => (e h).elim⟩
    choose f hf using cod
    let T := S.image f
    have card : T.card=S.card := Finset.card_image_of_injOn (by
      intro d hd e he eq
      have h := hf d hd
      rw [eq] at h
      exact h.unique (hf e he))
    have data (t:ℕ × ℤ) (ht:t∈T) : ∃ d, Bad d ∧ d.p≤⌊X⌋₊ ∧ Hit d t.1 t.2 := by
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨d,(hs hd).1,Nat.le_floor (hs hd).2,hf d hd⟩
    let U := T.filter (fun t => t.2.natAbs < 22)
    let V := T.filter (fun t => ¬ t.2.natAbs < 22)
    have tv := tail _ xf V (by
      intro t ht
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ht
      obtain ⟨d,_,px,h⟩ := data t hm
      exact ⟨h.growth.1,by omega,h.growth.2.trans px⟩)
    have su := main _ xf (U.image Prod.fst) (by
      intro b hb
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ht
      obtain ⟨d,hb,px,h⟩ := data t hm
      exact (smallIndex hb px h hn).2)
    have ul : U ⊆ U.image Prod.fst ×ˢ ({14,-10}:Finset ℤ) := by
      intro t ht
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ht
      obtain ⟨d,hb,px,h⟩ := data t hm
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,by
        simpa using (smallIndex hb px h hn).1⟩
    have u := Finset.card_le_card ul
    rw [Finset.card_product,show ({14,-10}:Finset ℤ).card=2 by decide] at u
    have sum : U.card+V.card=S.card :=
      (Finset.card_filter_add_card_filter_not (fun t : ℕ × ℤ => t.2.natAbs < 22)).trans card
    have v : (S.card:ℝ)≤ ↑V.card+2*((U.image Prod.fst).card:ℝ) := by
      exact_mod_cast (show S.card ≤ V.card+2*(U.image Prod.fst).card by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith : 0≤X))
        (by norm_num : (0:ℝ)≤1/20)) (by positivity : 0≤A+2*B))
    linarith
  have fin : (exceptions X).Finite := by
    by_contra bad
    obtain ⟨s,sub,eq⟩ := Set.Infinite.exists_subset_card_eq bad (⌊(A+2*B)*X^((1:ℝ)/20)⌋₊+1)
    have h := cut s sub
    rw [eq,Nat.cast_add,Nat.cast_one] at h
    exact (Nat.lt_floor_add_one _).not_ge h
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact cut _ (fun _ h => fin.mem_toFinset.mp h)
#print axioms rareRows
end Counts
