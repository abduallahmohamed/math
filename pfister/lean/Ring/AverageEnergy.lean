import Ring.AverageCore
import Ring.AverageDet
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

open MeasureTheory.Measure
theorem avg_change_energy (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (χ : AvgCut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space → ℝ, Continuous f → HasCompactSupport f →
      (∫ p, (χ.val p * f (avgPoint ε Y p))^2) ≤ C * ∫ p, (f p)^2 := by
  let : IsAddHaarMeasure (volume : Measure (XY × ℝ)) := by rw [volume_eq_prod]; infer_instance
  let S := tsupport χ.val
  let F := avgCoords ∘ avgPoint ε Y
  let J (p : XY × ℝ) := |(fderiv ℝ F p).det|
  have hS : IsCompact S := χ.compact
  have hd : ContDiff ℝ ∞ F := avgCoords.contDiff.comp (avgPoint_smooth ε hy)
  have hj : Continuous J :=
    (ContinuousLinearMap.continuous_det.comp (hd.continuous_fderiv (by simp))).abs
  have hpos (p : XY × ℝ) (hp : p ∈ S) : 0 < J p := abs_pos.mpr (avgPoint_det he hy p (χ.supp hp))
  have hc : ContinuousOn (fun p => χ.val p ^ 2 / J p) S :=
    (χ.smooth.continuous.pow 2).continuousOn.div hj.continuousOn (fun p hp => (hpos p hp).ne')
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro f hf hk
  let G := fun p => f (avgCoords.symm p)^2
  have hG : Integrable G := by
    have hK := hk.comp_homeomorph avgCoords.symm.toHomeomorph
    unfold G
    simp_rw [sq]
    have H := hf.comp avgCoords.symm.continuous
    exact (H.mul H).integrable_of_hasCompactSupport hK.mul_left

  have hF : InjOn F S := avgCoords.injective.comp_injOn ((avgPoint_inj he hy).mono χ.supp)
  have hdF (p) (_ : p ∈ S) : HasFDerivWithinAt F (fderiv ℝ F p) S p :=
    (hd.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
  have hI : IntegrableOn (fun p => J p • G (F p)) S :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS.measurableSet hdF hF G).mp
      hG.integrableOn
  have ht : (∫ p, G p) = ∫ p, f p ^ 2 := by
    rw [← avgCoords_mp.integral_comp avgCoords.toHomeomorph.measurableEmbedding]
    simp [G]
  rw [← ht,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (f := fun p => (χ.val p * f (avgPoint ε Y p))^2)
    (fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := F '' S) hG (Eventually.of_forall fun _ => sq_nonneg _)) (abs_nonneg M))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet hdF hF G,
    ← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hI.const_mul _)
  filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
  have hm : χ.val p ^ 2 ≤ |M| * J p := by
    apply (div_le_iff₀ (hpos p hp)).mp
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hM p hp).trans (le_abs_self M))
  change (χ.val p * f (avgPoint ε Y p))^2 ≤ |M| * (J p • G (F p))
  simp only [G,F,Function.comp_apply,avgCoords.symm_apply_apply,smul_eq_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

end Dust.Spectral.Spatial
