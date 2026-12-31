import Linnik
import AllCounts
import Fibers

namespace Counts

/-- The least nonresidue exceeds the orbit parameter for each exceptional row. -/
theorem Hit.nonresidue {d : Data} {b : ℕ} {j : ℤ} (h : Hit d b j) (bad : Bad d) :
    ∃ v, Offset.Least d.p v ∧ b < v := by
  obtain ⟨_,_,c,v,off,lv,hv⟩ := bad
  obtain ⟨_,_,_,_,bm,_,c',_,ec,off',_⟩ := h
  exact ⟨v,lv,by omega⟩

/-- A fixed, ε-dependent interval of indices suffices. In this interval
charge each small parameter to (b,j) and each large one to (p,j).
The latter primes all have least nonresidue greater than X^ε. -/
theorem rareCountEps (ε : ℝ) (he : 0 < ε) : ∃ C:ℝ, 0<C ∧ ∀ X:ℝ, 1≤X →
    (exceptions X).Finite ∧ ((exceptions X).ncard:ℝ)≤C*X^ε := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  let J := n+1
  obtain ⟨A,ap,tail⟩ := tailBound J (by unfold J; omega) ε (by simpa [J] using hn)
  obtain ⟨B,bp,main⟩ := Linnik.uniform ε he
  let I := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let C := A+(1+B)*(I.card:ℝ)
  have cp : 0<C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro X xp
  have x0 : 0<X := lt_of_lt_of_le zero_lt_one xp
  have xf : 1≤⌊X⌋₊ := Nat.le_floor (by simpa using xp)
  have cut (S:Finset Data) (hs : (↑S:Set Data) ⊆ exceptions X) :
      (S.card:ℝ) ≤ C*X^ε := by
    have cod : ∀ d:Data, ∃ t:ℕ × ℤ, d∈S → Hit d t.1 t.2 := by
      intro d
      by_cases e : d∈S
      · obtain ⟨t,h⟩ := encode (.inr (hs e).1)
        exact ⟨t,fun _ => h⟩
      exact ⟨(0,0),fun h => (e h).elim⟩
    choose f hf using cod
    have inj : Set.InjOn f ↑S := by
      intro d hd e he eq
      have h := hf d hd
      rw [eq] at h
      exact h.unique (hf e he)
    let U := S.filter (fun d => (f d).2.natAbs < J)
    let V := S.filter (fun d => ¬ (f d).2.natAbs < J)
    have sv : V ⊆ S := Finset.filter_subset _ _
    have tv : (V.card:ℝ) ≤ A*X^ε := by
      have v := tail _ xf (V.image f) (by
        intro t ht
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hd
        have h := (hf d hm).growth
        exact ⟨h.1,le_of_not_gt hn,h.2.trans (Nat.le_floor (hs hm).2)⟩)
      rw [Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr sv))] at v
      exact v.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le x0.le) he.le) ap.le)
    have iu (d : Data) (hd : d ∈ U) : (f d).2 ∈ I := by
      obtain ⟨_,hl⟩ := Finset.mem_filter.mp hd
      rw [Finset.mem_Icc]
      omega
    have su : U ⊆ S := Finset.filter_subset _ _
    let L := U.filter (fun d => ((f d).1:ℝ) ≤ X^ε)
    let H := U.filter (fun d => ¬ ((f d).1:ℝ) ≤ X^ε)
    have sl : L ⊆ U := Finset.filter_subset _ _
    have sh : H ⊆ U := Finset.filter_subset _ _
    have lt : (L.card:ℝ) ≤ X^ε * I.card := by
      have l : L.card ≤ (Finset.Icc 1 ⌊X^ε⌋₊ ×ˢ I).card :=
        Finset.card_le_card_of_injOn f (by
          intro d hd
          have hg := (hf d (su (sl hd))).growth.1
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
            Nat.le_floor (Finset.mem_filter.mp hd).2⟩,iu d (sl hd)⟩)
          (inj.mono (Finset.coe_subset.mpr (sl.trans su)))
      rw [Finset.card_product,Nat.card_Icc,Nat.add_sub_cancel] at l
      exact (Nat.cast_le.mpr l).trans (by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))
    let P := H.image Data.p
    have up : (P.card:ℝ) ≤ B*X^ε := by
      refine le_trans (main X xp P ?_) (le_mul_of_one_le_right bp.le (Real.one_le_rpow xp he.le))
      intro p hp
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
      have hm := su (sh hd)
      obtain ⟨bad,px⟩ := hs hm
      obtain ⟨v,lv,bv⟩ := (hf d hm).nonresidue bad
      exact ⟨bad.2.1,px,v,lv,lt_trans (lt_of_not_ge (Finset.mem_filter.mp hd).2)
        (by exact_mod_cast bv)⟩
    have ht : (H.card:ℝ) ≤ B*X^ε * I.card := by
      have h : H.card ≤ (P ×ˢ I).card := by
        apply Finset.card_le_card_of_injOn (fun d => (d.p,(f d).2))
        · intro d hd
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Data.p hd,iu d (sh hd)⟩
        intro d hd e he eq
        obtain ⟨ep,ej⟩ := Prod.mk.inj eq
        have a := hf d (su (sh hd))
        have b := hf e (su (sh he))
        rw [ej] at a
        have eb := a.parameter b ep
        rw [eb] at a
        exact a.unique b
      rw [Finset.card_product] at h
      exact (Nat.cast_le.mpr h).trans (by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right up (Nat.cast_nonneg _))
    have us : U.card+V.card=S.card :=
      Finset.card_filter_add_card_filter_not (fun d : Data => (f d).2.natAbs < J)
    have lu : L.card+H.card=U.card :=
      Finset.card_filter_add_card_filter_not (fun d : Data => ((f d).1:ℝ) ≤ X^ε)
    rw [← us,← lu,Nat.cast_add,Nat.cast_add]
    exact (add_le_add (add_le_add lt ht) tv).trans (by unfold C; exact le_of_eq (by ring))
  have fin : (exceptions X).Finite := by
    by_contra bad
    obtain ⟨s,sub,eq⟩ := Set.Infinite.exists_subset_card_eq bad (⌊C*X^ε⌋₊+1)
    have h := cut s sub
    rw [eq,Nat.cast_add,Nat.cast_one] at h
    exact (Nat.lt_floor_add_one _).not_ge h
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact cut _ (fun _ h => fin.mem_toFinset.mp h)

theorem primeEqualityCountEps (ε : ℝ) (he : 0 < ε) : ∃ C:ℝ, 0<C ∧ ∀ X:ℝ, 1≤X →
    (primeEqualities X).Finite ∧ ((primeEqualities X).ncard:ℝ)≤C*X^ε := by
  obtain ⟨C,cp,h⟩ := rareCountEps ε he
  refine ⟨C,cp,?_⟩
  intro X hx
  obtain ⟨fin,up⟩ := h X hx
  exact ⟨fin.subset (primeEquality_bad X),
    le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard (primeEquality_bad X) fin)) up⟩
#print axioms rareCountEps
#print axioms primeEqualityCountEps
end Counts
