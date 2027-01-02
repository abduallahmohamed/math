import Ring.AverageCore

noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology
namespace Dust.Spectral.Spatial
variable {s : ℝ} {Y : XY → XY}

theorem avg_eval (hs : 3/2 < s) (ε : ℝ) (hy : BaselineChart Y) (χ : AvgCut) (z : XY) :
    ∃ A : Coeff →L[ℝ] ℝ, ∀ a, A a = fiberAvg ε Y χ (scalar hs a) z := by
  have hpair : Continuous (fun t : ℝ => (z,t)) := continuous_const.prodMk continuous_id
  have hc : Continuous (fun t : ℝ => χ.val (z,t)) := χ.smooth.continuous.comp hpair
  have hk : HasCompactSupport (fun t : ℝ => χ.val (z,t)) := by
    apply HasCompactSupport.of_support_subset_isCompact (χ.compact.image continuous_snd)
    intro t ht
    exact ⟨(z,t),subset_tsupport χ.val ht,rfl⟩
  have hi (a : Coeff) :
      Integrable (fun t : ℝ => χ.val (z,t) * scalar hs a (avgPoint ε Y (z,t))) := by
    have h := (scalar_continuous hs a).comp ((avgPoint_smooth ε hy).continuous.comp hpair)
    exact (hc.mul h).integrable_of_hasCompactSupport hk.mul_right
  let L : Coeff →ₗ[ℝ] ℝ := {
    toFun := fun a => fiberAvg ε Y χ (scalar hs a) z
    map_add' := by
      intro a b
      simp only [fiberAvg,scalar,map_add,add_apply,
        Complex.add_re,mul_add]
      exact integral_add (hi a) (hi b)
    map_smul' := by
      intro r a
      simp only [fiberAvg,scalar,map_smul,smul_apply,
        Complex.smul_re,smul_eq_mul,RingHom.id_apply]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => mul_left_comm _ _ _) }
  refine ⟨L.mkContinuous ((∫ t : ℝ, ‖χ.val (z,t)‖) * ‖sobolevEmbed hs‖) ?_,fun a => rfl⟩
  intro a
  rw [mul_assoc,← integral_mul_const]
  apply norm_integral_le_of_norm_le
    ((hc.integrable_of_hasCompactSupport hk).norm.mul_const _)
  filter_upwards with t
  rw [norm_mul,Real.norm_eq_abs (scalar _ _ _)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (((sobolevEmbed hs a).norm_coe_le_norm _).trans ((sobolevEmbed hs).le_opNorm a)))
      (norm_nonneg _)

end Dust.Spectral.Spatial
