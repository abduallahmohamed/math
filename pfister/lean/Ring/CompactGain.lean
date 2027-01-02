import Ring.LocalGain
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

theorem compact_gain (s : ℝ) :
    ∃ A : Coeff × Vec →L[ℝ] Coeff, ∀ (f : Space → ℝ) x (y : Vec),
      ContDiff ℝ 1 f → HasCompactSupport f → LocalRep 0 x f →
      (∀ i : Fin 3, LocalRep (s-1) (y i) (partialD i.succ f)) →
      LocalRep s (A (x,y)) f := by
  let n := ⌈s⌉₊
  have hn : s ≤ 2*n := by linarith [Nat.le_ceil s, Nat.cast_nonneg (α := ℝ) n]
  let A := (smooth_exists hn).choose
  let B := fun i : Fin 3 => (rec_exists s n i).choose
  let C : Vec →L[ℝ] Coeff := ∑ i : Fin 3, (B i).comp (.proj i)
  refine ⟨A.comp (.fst ℝ _ _) + C.comp (.snd ℝ _ _),?_⟩
  intro f x y hf hc hx hy
  have he (i : Fin 3) : represent s (B i (y i)) =
      reconstruct n (D i (D i (represent 0 x))) := by
    have h := rep_unique (hy i) (rep_diff hx hf hc i)
    rw [diff_spec] at h
    unfold B
    rw [(rec_exists s n i).choose_spec,h]
  obtain ⟨b,hb,hg⟩ := hx
  refine ⟨b,?_,hg⟩
  change represent s (A x + C y) = _
  have eq : C y = ∑ i, B i (y i) := by
    unfold C
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    rfl
  have hA : represent s (A x) = smoothPart n (represent 0 x) :=
    (smooth_exists hn).choose_spec x
  rw [eq,map_add,hA,map_sum]
  simp only [he,← map_sum]
  have hid := reconstruct_identity n (represent 0 x)
  rw [laplacian_eq_sum axes] at hid
  exact hid.trans hb

end Dust.Spectral.Spatial
