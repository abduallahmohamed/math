import Ring.TurnBase
import Ring.CompactGain
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

theorem turn_derivative {t : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (ih : ∀ χ, TurnBound ε Y (s-1) (t-1) χ)
    (χ : TraceCut) (i : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Spectral.Coeff) (f : XY → ℝ), PlaneRep s x f →
      ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ y, LocalRep (t-1) y (partialD i.succ (χ.val * (f ∘ tubeLabel ε Y))) ∧
        ‖y‖ ≤ K * ‖x‖ := by
  obtain ⟨d,c,hc⟩ := turn_chain he hy χ i
  obtain ⟨A,hA,h0⟩ := ih d
  unfold TurnBound at ih
  choose B hB h1 using fun j => ih (c j)
  have hs : s-1 ≤ s := by linarith
  refine ⟨A * ‖planeLower hs‖ + ∑ j, B j * ‖Spectral.partialOp s j‖,
    add_nonneg (mul_nonneg hA (norm_nonneg _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (norm_nonneg _)),?_⟩
  intro x f hx hf hk
  obtain ⟨a,ha,na⟩ := h0 _ f (plane_rep_lower hx hs) hf hk
  choose b hb nb using fun j => h1 j _ _ (plane_rep_diff hx hf hk j)
    (labelDir_smooth_compact hf hk _).1 (labelDir_smooth_compact hf hk _).2
  rw [hc f hf]
  refine ⟨a + ∑ j, b j, rep_add ha (by rw [Fin.sum_univ_two,Fin.sum_univ_two]; exact rep_add (hb 0) (hb 1)),?_⟩
  rw [add_mul, Finset.sum_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [mul_assoc]
    exact na.trans (mul_le_mul_of_nonneg_left ((planeLower hs).le_opNorm x) hA)
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact (nb j).trans (mul_le_mul_of_nonneg_left ((Spectral.partialOp s j).le_opNorm x) (hB j))

theorem turn_step {t : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hs : 0 ≤ s)
    (ih : ∀ χ, TurnBound ε Y (s-1) (t-1) χ) (χ : TraceCut) : TurnBound ε Y s t χ := by
  obtain ⟨C,hC,hc⟩ := turn_base he hy hs χ
  choose K hK hk using turn_derivative he hy ih χ
  obtain ⟨A,hA⟩ := compact_gain t
  have hn : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
  refine ⟨‖A‖ * (C + ∑ i, K i),by positivity,?_⟩
  intro x f hx hf hcp
  obtain ⟨b,hb,hb'⟩ := hc x f hx hf hcp
  choose y hrep hy' using fun i => hk i x f hx hf hcp
  obtain ⟨hd,hsu⟩ := turn_smooth he hy χ hf
  refine ⟨_,hA _ b y (hd.of_le (by simp)) hsu hb hrep,?_⟩
  rw [mul_assoc]
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def,max_le_iff]
  refine ⟨hb'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) (norm_nonneg _)),?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  exact (hy' i).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := K) (fun j _ => hK j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hC)) (norm_nonneg _))


theorem turn_bound (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (n : ℕ) :
    ∀ χ, TurnBound ε Y n n χ := by
  induction n with
  | zero => push_cast; exact turn_base he hy le_rfl
  | succ n ih =>
    apply turn_step he hy (by positivity)
    push_cast
    rw [add_sub_cancel_right]
    exact ih

end Dust.Spectral.Spatial
