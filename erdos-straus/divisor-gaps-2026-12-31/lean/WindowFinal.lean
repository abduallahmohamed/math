import Mathlib.Data.Set.Card
import RowData
import SeedCount
import WindowCount
import WindowReduce

/-! Uniform bound for the number of marked rows with a nearby divisor. -/
open Finset Counts SeedCount
namespace Window

private def coord (d : Data) : ℤ × ℤ := (4*d.R, 4*(d.n:ℤ)-d.p)

/-- A description of the reduced pair that records the six integer parameters and a sign. -/
private def certificate (d : Data) (r : Seed × Bool) : Prop :=
  let (t,u,w,k,a,b) := r.1
  let c : ℤ := (if r.2 then -(↑(t*u*w) : ℤ) else ↑(t*u*w)) - a - b
  let H : ℤ := ↑(k*(t*u^2))
  let P : ℤ := ↑(4*(t*u^2) : ℕ)
  d.y=t*u^2 ∧ d.s=k*d.R ∧ c=(d.p:ℤ)-4*d.R ∧ conic c H P a b ∧
  5≤H ∧ 0<P ∧ 0<(a:ℤ) ∧ (a:ℤ)≤b ∧ (b:ℤ)≤other c H a b ∧
  ∃ n, Replay c H a b (coord d).1 (coord d).2 n ∨ Replay c H a b (coord d).2 (coord d).1 n

private def inWindow (X C : ℕ) (d : Data) : Prop :=
  Counts.Valid d ∧ X≤d.p ∧ d.p≤2*X ∧ d.p≤4*d.R+C ∧ 4*d.R≤d.p+C

/-- One signed seed and one coordinate pair recover the entire marked row. -/
private theorem unique {r : Seed × Bool} {d e : Data}
    (hd : Counts.Valid d) (he : Counts.Valid e)
    (a : certificate d r) (b : certificate e r) (h : coord d=coord e) :
    d=e := by
  rcases r with ⟨⟨t,u,w,k,v,z⟩,sgn⟩
  dsimp only [certificate] at a b
  simp only [coord,Prod.mk.injEq] at h
  obtain ⟨dy,ds,dc,_⟩ := a
  obtain ⟨ey,es,ec,_⟩ := b
  have R : d.R=e.R := by omega
  exact Data.ext_choice hd he (by omega) R (by omega) (by rw [ds,es,R]) (dy.trans ey.symm)

private theorem perSeed {r : Seed × Bool} {X C : ℕ} (cx : C≤X)
    (F : Finset Data) (hf : ∀ d∈F, inWindow X C d ∧ certificate d r) : F.card ≤ 24 := by
  have inj : Set.InjOn coord (↑F : Set Data) := by
    intro d hd e he h
    exact unique (hf d hd).1.1 (hf e he).1.1 (hf d hd).2 (hf e he).2 h
  rcases F.eq_empty_or_nonempty with h|⟨d,hd⟩
  · simp [h]
  rw [← Finset.card_image_of_injOn inj]
  rcases r with ⟨⟨t,u,w,k,a,b⟩,sgn⟩
  let c : ℤ := (if sgn then -(↑(t*u*w) : ℤ) else ↑(t*u*w)) - a - b
  obtain ⟨_,_,_,_,hi⟩ := (hf d hd).1
  have cert := (hf d hd).2
  dsimp only [certificate] at cert
  obtain ⟨_,_,dc,h,g,p,ap,ab,bot,_⟩ := cert
  have low : -(X:ℤ)≤c := by dsimp only [c]; omega
  apply targetCount _ h g p ap ab bot low
  intro v hv
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨_,left,right,_⟩ := (hf e he).1
  have cert' := (hf e he).2
  dsimp only [certificate] at cert'
  obtain ⟨_,_,ec,_,_,_,_,_,_,path⟩ := cert'
  exact ⟨by dsimp only [coord]; omega,by dsimp only [coord]; omega,path⟩

private theorem aggregate {X C : ℕ} (cx : C≤X)
    (S : Finset Data) (hs : ∀ d∈S, inWindow X C d)
    (cover : ∀ d∈S, ∃ r : Seed × Bool, SeedCount.Valid C r.1 ∧ certificate d r) :
    ∃ T : Finset Seed, (∀ x∈T, SeedCount.Valid C x) ∧ S.card ≤ T.card * 48 := by
  classical
  choose! g hg using cover
  let T := S.image (fun d => (g d).1)
  refine ⟨T,?_,?_⟩
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact (hg d hd).1
  let W := T ×ˢ (Finset.univ : Finset Bool)
  have maps : (↑S : Set Data).MapsTo g (↑W : Set (Seed × Bool)) := by
    intro d hd
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hd,Finset.mem_univ _⟩
  calc
    S.card = ∑ r ∈ W, (S.filter fun d => g d=r).card := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _ ∈ W, 24 := by
      apply Finset.sum_le_sum
      intro r _
      apply perSeed cx (r:=r)
      intro d hd
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hd
      rw [← e]
      exact ⟨hs d h,(hg d h).2⟩
    _ = T.card * 48 := by simp [W,Nat.mul_assoc]

theorem finiteBound {ε : ℝ} (he : 0<ε) :
    ∃ A : ℝ, 0<A ∧ ∀ X C : ℕ, 1≤C → C≤X → ∀ S : Finset Data,
      (∀ d∈S, Counts.Valid d ∧ X≤d.p ∧ d.p≤2*X ∧ d.p≤4*d.R+C ∧ 4*d.R≤d.p+C) →
        (S.card:ℝ) ≤ A*(C:ℝ)^(1+ε) := by
  obtain ⟨A,ap,bound⟩ := SeedCount.bound he
  refine ⟨A*48,by positivity,?_⟩
  intro X C cp cx S hs
  have cover : ∀ d∈S, ∃ r : Seed × Bool, SeedCount.Valid C r.1 ∧ certificate d r := by
    intro d hd
    obtain ⟨valid,_,_,lo,hi⟩ := hs d hd
    obtain ⟨t,u,w,k,a,b,neg,p,l,e,y,s,h⟩ := reduce valid cp lo hi
    exact ⟨((t,u,w,k,a,b),neg),⟨p,l,e⟩,y,s,h⟩
  obtain ⟨T,hT,le⟩ := aggregate cx S hs cover
  calc
    (S.card : ℝ) ≤ (T.card : ℝ) * 48 := by exact_mod_cast le
    _ ≤ (A*(C:ℝ)^(1+ε)) * 48 := mul_le_mul_of_nonneg_right (bound C cp T hT) (by norm_num)
    _ = _ := by ring

/-- The complete set of marked rows in a real dyadic and divisor window. -/
def nearby (X C : ℝ) : Set Data :=
  {d | Counts.Valid d ∧ X ≤ (d.p:ℝ) ∧ (d.p:ℝ) ≤ 2*X ∧ |(d.p:ℝ)-4*d.R| ≤ C}

private theorem roundWindow {d : Data} {X C : ℝ} (h : d∈nearby X C) :
    inWindow ⌈X⌉₊ ⌊C⌋₊ d := by
  obtain ⟨valid,lo,hi,abs⟩ := h
  refine ⟨valid,Nat.ceil_le.mpr lo,?_,?_,?_⟩
  · have bound := hi.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil X) (show (0:ℝ)≤2 by norm_num))
    exact_mod_cast bound
  · by_cases e : d.p≤4*d.R
    · omega
    have cut : d.p-4*d.R≤⌊C⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
      exact (abs_le.mp abs).2
    omega
  · by_cases e : 4*d.R≤d.p
    · omega
    have cut : 4*d.R-d.p≤⌊C⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
      linarith [(abs_le.mp abs).1]
    omega

/-- Theorem 5. The implied constant depends only on ε, even for real X and C. -/
theorem realBound {ε : ℝ} (he : 0<ε) :
    ∃ A : ℝ, 0<A ∧ ∀ X C : ℝ, 1≤C → C≤X →
      (nearby X C).Finite ∧ ((nearby X C).ncard:ℝ) ≤ A*C^(1+ε) := by
  obtain ⟨A,ap,bound⟩ := finiteBound he
  refine ⟨A,ap,?_⟩
  intro X C cp cx
  have cp' : 1≤⌊C⌋₊ := Nat.le_floor (by simpa using cp)
  have cx' : ⌊C⌋₊≤⌈X⌉₊ := by
    have f := (Nat.floor_le (by linarith : 0≤C)).trans (cx.trans (Nat.le_ceil X))
    exact_mod_cast f
  have cut (S : Finset Data) (hs : (↑S : Set Data) ⊆ nearby X C) :
      (S.card:ℝ) ≤ A*C^(1+ε) :=
    (bound _ _ cp' cx' S (fun _ h => roundWindow (hs h))).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) (by linarith)) ap.le)
  have fin : (nearby X C).Finite := by
    by_contra bad
    obtain ⟨s,sub,eq⟩ := Set.Infinite.exists_subset_card_eq bad (⌊A*C^(1+ε)⌋₊+1)
    have h := cut s sub
    rw [eq,Nat.cast_add,Nat.cast_one] at h
    exact (Nat.lt_floor_add_one _).not_ge h
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact cut _ (fun _ h => fin.mem_toFinset.mp h)

#print axioms finiteBound
#print axioms realBound
end Window
