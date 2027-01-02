import Ring.FluxContinuity
import Ring.FluxScaling
import Ring.FluxFlat
noncomputable section
open Filter Topology Set
namespace Dust.Spectral

lemma jetEnergy_pos {P : fluxData} (hp : P ≠ 0) : 0 < jetEnergy P := by
  have he : 0 ≤ ∑ i, ‖P.2 i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra! h
  unfold jetEnergy at h
  have h₁ : P.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg P.1])
  have h₂ : P.2 = 0 := by
    funext i
    have hi := Finset.single_le_sum (f:=fun j => ‖P.2 j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P.1‖,norm_nonneg (P.2 i)])
  exact hp (Prod.ext h₁ h₂)

set_option maxHeartbeats 1400000
lemma homogeneous_near {E V : Type} [TopologicalSpace E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (flatCoeff : E) (jetError : E → V → ℝ) (jetEnergy : V → ℝ)
    (jetError_cont : Continuous (fun p : E × V => jetError p.1 p.2))
    (jetEnergy_cont : Continuous jetEnergy)
    (jetEnergy_pos : ∀ {P : V}, P ≠ 0 → 0 < jetEnergy P)
    (jetError_flat : ∀ P, jetError flatCoeff P = 0)
    (jetError_smul : ∀ K P (r : ℝ), jetError K (r • P) = r^2 * jetError K P)
    (jetEnergy_smul : ∀ P (r : ℝ), jetEnergy (r • P) = r^2 * jetEnergy P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ K in 𝓝 flatCoeff, ∀ P, jetError K P ≤ η^2 * jetEnergy P := by
  let s := {p : E × V | jetError p.1 p.2 < η^2 * jetEnergy p.2}
  have ho : IsOpen s := isOpen_lt jetError_cont
    (continuous_const.mul (jetEnergy_cont.comp continuous_snd))
  have hu : ({flatCoeff} : Set E) ×ˢ Metric.sphere (0:V) 1 ⊆ s := by
    rintro ⟨K,P⟩ ⟨hk,hp⟩
    change K = flatCoeff at hk
    subst K
    have hn : P ≠ 0 := by
      intro h
      simp [h] at hp
    change jetError flatCoeff P < η^2 * jetEnergy P
    rw [jetError_flat]
    exact mul_pos (by positivity) (jetEnergy_pos hn)
  obtain ⟨U,W,hU,_,hk,hp,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hu
  filter_upwards [hU.mem_nhds (hk (mem_singleton flatCoeff))] with K hK
  intro P
  by_cases hP : P = 0
  · have he := jetError_smul K P 0
    have hf := jetEnergy_smul P 0
    simp at he hf
    rw [hP,he,hf,mul_zero]
  have hn := norm_pos_iff.mpr hP
  have hm : ‖P‖⁻¹ • P ∈ Metric.sphere (0:V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hn.ne']
  have hl : jetError K (‖P‖⁻¹ • P) < η^2 * jetEnergy (‖P‖⁻¹ • P) := @h (K,‖P‖⁻¹ • P) ⟨hK,hp hm⟩
  rw [jetError_smul,jetEnergy_smul,mul_left_comm (η^2)] at hl
  exact (lt_of_mul_lt_mul_left hl (sq_nonneg _)).le
theorem jet_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ K in 𝓝 flatCoeff, ∀ P, jetError K P ≤ η^2 * jetEnergy P :=
  homogeneous_near flatCoeff jetError jetEnergy jetError_cont jetEnergy_cont
    jetEnergy_pos jetError_flat jetError_smul jetEnergy_smul hη
end Dust.Spectral
