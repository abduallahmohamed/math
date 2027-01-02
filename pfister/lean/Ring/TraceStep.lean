import Ring.TraceBase
import Ring.CompactGain
import Ring.TraceDerivativeBound
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

theorem trace_step {t : ℝ} (hs : 1 ≤ s)
    (ih : ∀ χ, TraceBound (s-1) (t-1) χ) (χ : TraceCut) : TraceBound s t χ := by
  obtain ⟨C,hC,hc⟩ := trace_base hs χ
  choose K hK hk using trace_derivative ih χ
  obtain ⟨A,hA⟩ := compact_gain t
  have hn : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
  refine ⟨‖A‖ * (C + ∑ i, K i),by positivity,?_⟩
  intro x f hx hf hcp
  obtain ⟨b,hb,hb'⟩ := hc x f hx hf hcp
  choose y hy hy' using fun i => hk i x f hx hf hcp
  obtain ⟨hd,hsu⟩ := trace_smooth χ hf
  refine ⟨_,hA _ b y (hd.of_le (by simp)) hsu hb hy,?_⟩
  rw [mul_assoc]
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def,max_le_iff]
  refine ⟨hb'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) (norm_nonneg _)),?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  exact (hy' i).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := K) (fun j _ => hK j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hC)) (norm_nonneg _))

theorem trace_bound (n : ℕ) : ∀ χ, TraceBound ((n:ℝ)+1) n χ := by
  induction n with
  | zero => push_cast; exact trace_base (by norm_num)
  | succ n ih =>
    apply trace_step (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    push_cast
    rw [add_sub_cancel_right,add_sub_cancel_right]
    exact ih

end Dust.Spectral.Spatial
