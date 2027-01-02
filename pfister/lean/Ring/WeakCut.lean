import Ring.ProbeBridge
import Ring.Cutoff
import Ring.Remainder

noncomputable section
open MeasureTheory Metric Set Filter Dust.Finite Dust.Force
namespace Dust.Spectral

private abbrev DiskL2 := Lp ℝ 2 (diskMeasure 3)

private def cutFn (u : DiskL2) (p : Dust.Force.Plane) : ℂ :=
  ((diskCutoff (xy p) * u p : ℝ) : ℂ)

private lemma cut_out {p : Dust.Force.Plane} (h : p ∉ ball 0 3) : diskCutoff (xy p) = 0 := by
  apply diskCutoff_zero
  rw [xy_norm_sq]
  have h' : 3 ≤ ‖p‖ := le_of_not_gt fun hp => h (mem_ball_zero_iff.mpr hp)
  nlinarith

private lemma cut_eq (u : DiskL2) : (ball 0 3).indicator (cutFn u) = cutFn u := by
  funext p
  by_cases h : p ∈ ball 0 3
  · exact indicator_of_mem h _
  · simp [indicator_of_notMem h, cutFn, cut_out h]

private lemma cut_meas (u : DiskL2) : AEStronglyMeasurable (cutFn u) (diskMeasure 3) :=
  Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
    ((diskCutoff_smooth.continuous.comp xy.continuous).aestronglyMeasurable.mul
      (Lp.memLp u).aestronglyMeasurable)

private lemma cut_bound (u : DiskL2) :
    ∀ᵐ p ∂diskMeasure 3, ‖cutFn u p‖ ≤ ‖u p‖ := by
  filter_upwards with p
  rw [cutFn,Complex.norm_real,norm_mul,Real.norm_of_nonneg (diskCutoff_bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (diskCutoff_bounds _).2

private lemma cut_mem (u : DiskL2) : MemLp (cutFn u) 2 volume := by
  rw [← cut_eq u, memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
  exact (Lp.memLp u).of_le (cut_meas u) (cut_bound u)

private def cutMap (u : DiskL2) : Coeff := (cut_mem u).toLp _
private lemma cut_ae (u : DiskL2) : ⇑(cutMap u) =ᵐ[volume] cutFn u :=
  (cut_mem u).coeFn_toLp

def weakCut : Lp ℝ 2 (diskMeasure 3) →L[ℝ] Coeff := by
  let A : DiskL2 →ₗ[ℝ] Coeff :=
    { toFun := cutMap
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [cut_ae (u+v), cut_ae u, cut_ae v, Lp.coeFn_add (cutMap u) (cutMap v),
          (ae_restrict_iff' measurableSet_ball).mp (Lp.coeFn_add u v)] with p h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄, Pi.add_apply, h₂, h₃]
        by_cases hp : p ∈ ball 0 3
        · unfold cutFn; rw [h₅ hp, Pi.add_apply, mul_add, Complex.ofReal_add]
        · simp [cutFn, cut_out hp]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [cut_ae (c • u), cut_ae u, Lp.coeFn_smul c (cutMap u),
          (ae_restrict_iff' measurableSet_ball).mp (Lp.coeFn_smul c u)] with p h₁ h₂ h₃ h₄
        change cutMap (c • u) p = (c • cutMap u) p
        rw [h₁, h₃, Pi.smul_apply, h₂]
        by_cases hp : p ∈ ball 0 3
        · simp [cutFn, h₄ hp, Complex.real_smul, mul_left_comm]
        · simp [cutFn, cut_out hp] }
  refine A.mkContinuous 1 ?_
  intro u
  change ‖(cut_mem u).toLp _‖ ≤ 1 * ‖u‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def, ← cut_eq u,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne (eLpNorm_mono_ae (cut_meas u) (cut_bound u))

theorem weakCut_ae (u : Lp ℝ 2 (diskMeasure 3)) :
    ∀ᵐ p ∂volume, weakCut u p = ((diskCutoff (xy p) * u p : ℝ) : ℂ) := cut_ae u

theorem weakCut_rep {u : Lp ℝ 2 (diskMeasure 3)} {F : XY → ℝ}
    (h : ∀ᵐ p ∂diskMeasure 3, u p = F (xy p)) :
    IsRealRep (weakCut u) (fun z => diskCutoff z * F z) := by
  filter_upwards [weakCut_ae u, (ae_restrict_iff' measurableSet_ball).mp h] with p hp hq
  rw [hp]
  by_cases hm : p ∈ ball 0 3
  · rw [hq hm]
  · simp [cut_out hm]
end Dust.Spectral
#print axioms Dust.Spectral.weakCut_rep
