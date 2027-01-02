import Ring.AverageCore

noncomputable section
open Dust.Finite MeasureTheory Filter Set
namespace Dust.Spectral.Spatial

private lemma fiber_interval {f : ℝ → ℝ} (hf : Continuous f)
    (hz : ∀ t ∉ Icc (-1 : ℝ) 1, f t = 0) :
    (∫ t, f t)^2 ≤ 2 * ∫ t, f t^2 := by
  let m := ∫ t, f t
  let S := Icc (-1 : ℝ) 1
  have hm : (∫ t in S, f t) = m :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz
  have hs : (∫ t in S, f t^2) = ∫ t, f t^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hz t ht]; norm_num
  have hi : IntegrableOn (fun t => f t ^ 2) S := (hf.pow 2).integrableOn_Icc
  have hc : IntegrableOn (fun _ => m^2/4) S :=
    continuous_const.integrableOn_Icc
  have h : (∫ t in S, m * f t) ≤ ∫ t in S, f t^2 + m^2/4 := by
    exact integral_mono (hf.integrableOn_Icc.const_mul m) (hi.add hc)
      (fun t => by dsimp; nlinarith [sq_nonneg (f t - m/2)])
  rw [integral_const_mul,hm,integral_add hi hc,hs,setIntegral_const,smul_eq_mul] at h
  have hS : volume.real S = 2 := by simp [S,Real.volume_real_Icc]; norm_num
  rw [hS] at h
  change m^2 ≤ _
  nlinarith

theorem fiber_energy {g : XY × ℝ → ℝ} (hg : Continuous g) (hk : HasCompactSupport g)
    (hz : ∀ p, p ∉ avgRegion → g p = 0) :
    (∫ z : XY, (∫ t : ℝ, g (z,t))^2) ≤ 2 * ∫ p, g p ^ 2 := by
  have hi : Integrable (fun p => g p ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simp_rw [sq]
    exact (hg.mul hg).integrable_of_hasCompactSupport hk.mul_left
  rw [show (∫ p, g p ^ 2) = _ from integral_prod _ hi,← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.integral_prod_left.const_mul 2)
  filter_upwards with z
  exact fiber_interval (hg.comp (continuous_const.prodMk continuous_id)) fun t ht =>
    hz (z,t) fun h => ht (abs_le.mp h.2.le)

end Dust.Spectral.Spatial
