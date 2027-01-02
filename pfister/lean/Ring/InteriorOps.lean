import Ring.LocalGain
import Ring.InteriorData
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {U : Set Space} {s r : ℝ} {hs : 3/2 < s}

variable {F G : Action}

theorem Controls.add (h : Controls U hs r F) (k : Controls U hs r G) :
    Controls U hs r (fun f => F f + G f) := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨L,hL⟩ := k
  exact ⟨T+L,fun z f hz => rep_add (hT z f hz) (hL z f hz)⟩

theorem Controls.neg (h : Controls U hs r F) :
    Controls U hs r (fun f => -F f) := by
  obtain ⟨T,hT⟩ := h
  exact ⟨-T,fun z f hz => rep_neg (hT z f hz)⟩

theorem Controls.down {t : ℝ} (h : Controls U hs r F) (ht : t ≤ r) :
    Controls U hs t F := by
  obtain ⟨T,hT⟩ := h
  exact ⟨(lower ht).comp T,fun z f hz => rep_lower (hT z f hz) ht⟩

theorem controls_twice {A : Fin 3 → Action} (h : ∀ i, Controls U hs r (A i)) :
    Controls U hs r (fun f => (2:ℝ) • ∑ i, A i f) := by
  simp only [two_smul ℝ, Fin.sum_univ_three]
  have a := ((h 0).add (h 1)).add (h 2)
  exact a.add a

theorem controls_diff (h : Estimate U hs r) (χ : Cut U) (i : Fin 3) :
    Controls U hs (r-1) (fun f => partialD i.succ (χ.val * f)) := by
  obtain ⟨T,hT⟩ := h χ
  refine ⟨(diff r i).comp T,fun z f hz => rep_diff (hT z f hz) ?_ ?_ i⟩
  · exact (χ.smooth.of_le (by simp)).mul (hz.smooth.of_le (by norm_num))
  · exact χ.compact.mul_right

theorem controls_gain (χ : Cut U) (h : Controls U hs r (fun f => spaceLap (χ.val * f))) :
    Controls U hs (r+2) (fun f => χ.val * f) := by
  obtain ⟨T,hT⟩ := estimate_zero U hs χ
  obtain ⟨L,hL⟩ := h.down (show r+2-2 ≤ r by linarith)
  have hn : r+2 ≤ 2*(⌈r+2⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (r+2),Nat.cast_nonneg (α := ℝ) ⌈r+2⌉₊]
  refine ⟨(lapLift (r+2) hn).comp (T.prod L),fun z f hz =>
    lapLift_spec hn ?_ ?_ (hT z f hz) (hL z f hz)⟩
  · exact (χ.smooth.of_le (by simp)).mul hz.smooth
  · exact χ.compact.mul_right

end Dust.Spectral.Spatial
