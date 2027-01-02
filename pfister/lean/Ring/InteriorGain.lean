import Ring.InteriorOps
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {U : Set Space} {s r : ℝ} {hs : 3/2 < s}

theorem estimate_two (U : Set Space) (hs : 3/2 < s) : Estimate U hs 2 := by
  intro χ
  have h := ((controls_src χ hs).down (by linarith : 0 ≤ s)).add (estimate_zero U hs χ.lap)
  have k := controls_twice (A := fun i f => partialD i.succ χ.val * partialD i.succ f)
    (fun i => controls_grad (χ.der i) hs i)
  rw [show (2:ℝ) = 0+2 by norm_num]
  apply controls_gain
  obtain ⟨T,hT⟩ := h.add k
  refine ⟨T,fun z f hz => ?_⟩
  simp only [cut_lap χ.smooth hz.smooth]
  exact hT z f hz

theorem estimate_step (h : Estimate U hs r) {t : ℝ} (ht : t ≤ r-1) (hsrc : t ≤ s) :
    Estimate U hs (t+2) := by
  intro χ
  have a := ((controls_src χ hs).down hsrc).add
    (((h χ.lap).down (by linarith : t ≤ r)).neg)
  have b := controls_twice
    (A := fun i f => partialD i.succ (partialD i.succ χ.val * f))
    (fun i => (controls_diff h (χ.der i) i).down ht)
  apply controls_gain
  obtain ⟨T,hT⟩ := a.add b
  refine ⟨T,fun z f hz => ?_⟩
  simp only [cut_lap_div χ.smooth hz.smooth,sub_eq_add_neg]
  exact hT z f hz

theorem interior_gain (U : Set Space) (hs : 3/2 < s) : Estimate U hs (s+2) := by
  suffices ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ n → t ≤ s → Estimate U hs (t+2) from
    this ⌈s⌉₊ s (by linarith) (Nat.le_ceil _) le_rfl
  intro n
  induction n with
  | zero =>
    intro t ht hn _
    norm_num at hn
    rw [le_antisymm hn ht,zero_add]
    exact estimate_two U hs
  | succ n ih =>
    intro t _ hn hts
    push_cast at hn
    by_cases h : t ≤ 1
    · exact estimate_step (estimate_two U hs) (by linarith) hts
    · exact estimate_step (ih (t-1) (by linarith) (by linarith) (by linarith))
        (by linarith) hts

end Dust.Spectral.Spatial
