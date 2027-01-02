import Ring.TraceCylinder
import Ring.CylIntegral

noncomputable section
open Dust.Finite MeasureTheory Set Filter
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 650000

private lemma polar_slice_integrable {f : Space → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun z : XY => f ![z.1,0,z.2]^2) := by
  have h : Continuous (fun z : XY => (![z.1,0,z.2] : Space)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp <;> fun_prop
  apply ((hf.comp h).pow 2).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (hc.isCompact.image (show Continuous (fun p : Space => (p 0,p 2)) by fun_prop))
  intro z hz
  refine ⟨![z.1,0,z.2],subset_tsupport _ ?_,rfl⟩
  exact fun he => hz (by change f ![z.1,0,z.2]^2 = 0; rw [he]; norm_num)

private lemma polar_spin (θ : ℝ) (p : Space) :
    radial (spin θ p) = radial p ∧ meridianPoint (spin θ p) = meridianPoint p := by
  constructor
  · change Real.sqrt (radiusSq (rotation θ (Dust.xy p)) + p 2^2) = _
    rw [rotation_radius]
    rfl
  rw [meridianPoint,cylR_spin]
  rfl

/-- A radial indicator majorizes arbitrary angular cutoff variation. On its
support the cylindrical Jacobian is at most four. -/
theorem polar_energy {f : Space → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {χ : Space → ℝ} (hd : Continuous χ) (ho : ∀ p, 4 ≤ radial p → χ p = 0)
    (M : ℝ) (hb : ∀ p, |χ p| ≤ M) :
    (∫ p : Space, (χ p * f (meridianPoint p))^2) ≤
      M^2 * (2 * Real.pi * 4) * ∫ z : XY, f ![z.1,0,z.2]^2 := by
  let K := {p : Space | radial p ≤ 4}
  have hk : IsCompact K := by
    refine (isCompact_closedBall (0:Space) 4).of_isClosed_subset
      (isClosed_le radial_cont continuous_const) ?_
    intro p hp
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (space_norm_le_radial p).trans hp
  have hm : Continuous (fun p => f (meridianPoint p)) := by
    apply hf.comp (f := meridianPoint)
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp [meridianPoint,cylR] <;> fun_prop
  let G := K.indicator (fun p => (M * f (meridianPoint p))^2)
  have hg : Integrable G := (integrable_indicator_iff hk.measurableSet).mpr
    (((continuous_const.mul hm).pow 2).continuousOn.integrableOn_compact hk)
  have hχ : Integrable (fun p => (χ p * f (meridianPoint p))^2) := by
    apply ((hd.mul hm).pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro p hp
    by_contra h
    exact hp (by simp [ho p (le_of_not_ge h)])
  have hs (θ : ℝ) (p : Space) : G (spin θ p) = G p := by
    simp only [G,K,indicator,mem_ofPred_eq,(polar_spin θ p).1,(polar_spin θ p).2]
  refine (integral_mono hχ hg ?_).trans ?_
  · intro p
    change (χ p * f (meridianPoint p))^2 ≤ G p
    by_cases hp : radial p ≤ 4
    · rw [show G p = (M * f (meridianPoint p))^2 from indicator_of_mem (show p ∈ K from hp) _,
        mul_pow,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb p) 2
    simp [G,K,hp,ho p (le_of_not_ge hp)]
  rw [cyl_integral_all hs]
  let F := fun z : XY => M^2 * 4 * f ![z.1,0,z.2]^2
  have hi : Integrable F := (polar_slice_integrable hf hc).const_mul _
  have hj : (∫ z in {z : XY | 0 < z.1}, z.1 * G ![z.1,0,z.2]) ≤ ∫ z, F z := by
    refine le_trans ?_ (setIntegral_le_integral (s := {z : XY | 0 < z.1}) hi
      (ae_of_all _ fun z => by unfold F; positivity))
    have hS : MeasurableSet {z : XY | 0 < z.1} := measurableSet_lt measurable_const measurable_fst
    refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
    · filter_upwards [ae_restrict_mem hS] with z hz
      have hp : 0 < z.1 := hz
      have hG : 0 ≤ G := indicator_nonneg (fun p _ => sq_nonneg _)
      exact mul_nonneg hp.le (hG _)
    filter_upwards [ae_restrict_mem hS] with z hz
    have hp : 0 < z.1 := hz
    let p : Space := ![z.1,0,z.2]
    have he : meridianPoint p = p := by simp [meridianPoint,cylR,p,Real.sqrt_sq hp.le]
    change z.1 * G p ≤ M^2 * 4 * f p^2
    by_cases hk' : p ∈ K
    · have hl : z.1 ≤ 4 := (le_abs_self _).trans ((coord_le_radial p 0).trans hk')
      rw [show G p = _ from indicator_of_mem hk' (fun x => (M * f (meridianPoint x))^2),
        he,mul_pow,← mul_assoc,mul_comm z.1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) (sq_nonneg _)
    rw [show G p = 0 from indicator_of_notMem hk' _,mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2 * Real.pi)).trans_eq ?_
  unfold F
  rw [integral_const_mul]
  ring

end Dust.Spectral.Spatial
