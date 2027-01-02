import Ring.LpBridge

noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace Dust.Force

/-- Compare L² fields using any representatives given by the source integrals. -/
theorem squaredError_eq {R : ℝ} {u v : Lp ℝ 2 (diskMeasure R)} {K J : DiskKernel}
    (hu : ∀ᵐ p ∂diskMeasure R, u p = ∫ q in ball 0 R, K p q)
    (hv : ∀ᵐ p ∂diskMeasure R, v p = ∫ q in ball 0 R, J p q) :
    squaredError R K J = ‖u - v‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with p hp h₁ h₂
  rw [real_inner_self_eq_norm_sq, hp, Pi.sub_apply, h₁, h₂]
  rfl

/-- A common tolerance over the parameter unit ball controls the operator norm. -/
theorem operator_tendsto {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Type*} {l : Filter ι} {R : ℝ}
    {A : ι → P →L[ℝ] Lp ℝ 2 (diskMeasure R)} {B : P →L[ℝ] Lp ℝ 2 (diskMeasure R)}
    {K : ι → P → DiskKernel} {J : P → DiskKernel}
    (ha : ∀ᶠ i in l, ∀ v, ∀ᵐ p ∂diskMeasure R, A i v p = ∫ q in ball 0 R, K i v p q)
    (hb : ∀ v, ∀ᵐ p ∂diskMeasure R, B v p = ∫ q in ball 0 R, J v p q)
    (he : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ v, ‖v‖ ≤ 1 → squaredError R (K i v) (J v) < η) :
    Tendsto A l (𝓝 B) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [ha, he ((δ/2)^2) (by positivity)] with i hi h
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hδ)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hδ).le
  intro v hv
  have hs := h v hv.le
  rw [squaredError_eq (hi v) (hb v)] at hs
  rw [sub_apply]
  exact (lt_of_pow_lt_pow_left₀ 2 (half_pos hδ).le hs).le

end Dust.Force
#print axioms Dust.Force.operator_tendsto
