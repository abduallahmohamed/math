import Ring.AverageBase
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

theorem avg_derivative {t : ℝ} (hy : BaselineChart Y) (ih : ∀ χ, AverageBound ε Y (s-1) (t-1) χ)
    (χ : AvgCut) (i : Fin 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Coeff) (f : Space → ℝ), LocalRep s x f →
      ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ y, PlaneRep (t-1) y (labelDir (Finite.xy (Spectral.axes i)) (fiberAvg ε Y χ f)) ∧
        ‖y‖ ≤ K * ‖x‖ := by
  obtain ⟨d,c,hc⟩ := avg_chain ε hy χ (Finite.xy (Spectral.axes i))
  obtain ⟨A,hA,h0⟩ := ih d
  unfold AverageBound at ih
  choose B hB h1 using fun j => ih (c j)
  have hs : s-1 ≤ s := by linarith
  refine ⟨A * ‖lower hs‖ + ∑ j, B j * ‖diff s j‖,
    add_nonneg (mul_nonneg hA (norm_nonneg _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (norm_nonneg _)),?_⟩
  intro x f hx hf hk
  obtain ⟨a,ha,na⟩ := h0 _ f (rep_lower hx hs) hf hk
  choose b hb nb using fun j => h1 j _ _ (rep_diff hx (hf.of_le (by simp)) hk j)
    (smooth_stationary_partial hf j.succ) (hk.fderiv_apply ℝ _)
  rw [hc f hf]
  refine ⟨a + ∑ j, b j, plane_rep_add ha (plane_rep_sum hb),?_⟩
  rw [add_mul, Finset.sum_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [mul_assoc]
    exact na.trans (mul_le_mul_of_nonneg_left ((lower hs).le_opNorm x) hA)
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact (nb j).trans (mul_le_mul_of_nonneg_left ((diff s j).le_opNorm x) (hB j))

theorem avg_step {t : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hs : 0 ≤ s)
    (ih : ∀ χ, AverageBound ε Y (s-1) (t-1) χ) (χ : AvgCut) : AverageBound ε Y s t χ := by
  obtain ⟨C,hC,hc⟩ := avg_base he hy hs χ
  choose K hK hk using avg_derivative hy ih χ
  obtain ⟨A,hA⟩ := plane_compact_gain t
  have hn : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
  refine ⟨‖A‖ * (C + ∑ i, K i),by positivity,?_⟩
  intro x f hx hf hcp
  obtain ⟨b,hb,hb'⟩ := hc x f hx hf hcp
  choose y hrep hy' using fun i => hk i x f hx hf hcp
  obtain ⟨hd,hsu⟩ := avg_smooth ε hy χ hf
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


theorem avg_bound (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (n : ℕ) :
    ∀ χ, AverageBound ε Y n n χ := by
  induction n with
  | zero => push_cast; exact avg_base he hy le_rfl
  | succ n ih =>
    apply avg_step he hy (by positivity)
    push_cast
    rw [add_sub_cancel_right]
    exact ih

end Dust.Spectral.Spatial
