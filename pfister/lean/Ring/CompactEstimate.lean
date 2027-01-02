import Ring.CompactInput
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {t r : ℝ} {hs : 3/2 < s}

theorem compact_step (h : CompactEstimate hs r) (ht : t-1 ≤ r) (hs' : t-1 ≤ s) :
    CompactEstimate hs t := by
  intro χ
  obtain ⟨A,ha⟩ := compact_start hs χ
  choose B hb using fun i => h (χ.der i)
  obtain ⟨M,hm⟩ := cut_mul_exists hs χ.smooth χ.compact
  let V : CompactInput →L[ℝ] Vec := ContinuousLinearMap.pi fun i =>
    (lower ht).comp (B i) + (lower hs').comp
      (M.comp ((ContinuousLinearMap.proj i : Vec →L[ℝ] Coeff).comp (.snd ℝ _ _)))
  obtain ⟨L,hl⟩ := compact_gain t
  refine ⟨L.comp (A.prod V),fun z f hz => hl _ (A z) (V z)
    ((χ.smooth.of_le (by simp)).mul hz.smooth) χ.compact.mul_right (ha z f hz) ?_⟩
  intro i
  rw [compact_product χ hz.smooth]
  have he : LocalRep s (M (z.2 i)) (χ.val * partialD i.succ f) := by
    apply rep_embed hs
    intro p
    rw [hm,hz.grad,Pi.mul_apply,Complex.ofReal_mul]
  exact rep_add (rep_lower (hb i z f hz) ht) (rep_lower he hs')

theorem compact_estimate (hs : 3/2 < s) : CompactEstimate hs (s+1) := by
  suffices ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ n → t ≤ s+1 → CompactEstimate hs t from
    this ⌈s+1⌉₊ _ (by linarith) (Nat.le_ceil _) le_rfl
  intro n
  induction n with
  | zero =>
    intro t ht hn _
    norm_num at hn
    rw [le_antisymm hn ht]
    exact compact_start hs
  | succ n ih =>
    intro t _ hn hts
    push_cast at hn
    by_cases h : t ≤ 1
    · exact compact_step (compact_start hs) (by linarith) (by linarith)
    · exact compact_step (ih (t-1) (by linarith) (by linarith) (by linarith))
        le_rfl (by linarith)

end Dust.Spectral.Spatial
