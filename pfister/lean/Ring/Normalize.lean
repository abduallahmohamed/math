import Ring.UniformIntegral

/-! Pass from uniform one-sided estimates on the unit ball to increments
in an arbitrary real normed parameter space. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma unit_norm {h : P} (hne : h ≠ 0) : ‖‖h‖⁻¹ • h‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

theorem normalized_eventually {F : P → Prop} (h0 : F 0)
    (ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v : P, ‖v‖ ≤ 1 → F (t • v)) :
    ∀ᶠ y in 𝓝 (0:P), F y := by
  have hnorm : Tendsto (norm : P → ℝ) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  filter_upwards [eventually_nhdsWithin_iff.mp (hnorm.eventually ht)] with y hy
  by_cases h : y = 0
  · exact h.symm ▸ h0
  have hv := hy h (‖y‖⁻¹ • y) (unit_norm h)
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)] at hv

theorem normalized_limit {R : ℝ} {K D : P → DiskKernel}
    (hs : ∀ (c : ℝ) h, D (c • h) = fun p q => c * D h p q)
    (hlim : ∀ η : ℝ, 0 < η → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v : P, ‖v‖ ≤ 1 →
      squaredError R (fun p q => (K (t • v) p q - K 0 p q)/t) (D v) < η) :
    Tendsto (fun h => squaredError R (fun p q => (K ((0:P)+h) p q - K 0 p q)/‖h‖)
      (fun p q => D h p q /‖h‖)) (𝓝[≠] 0) (𝓝 0) := by
  have hnorm : Tendsto (norm : P → ℝ) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [self_mem_nhdsWithin, hnorm.eventually (hlim η hη)] with h hn ht
  change h ≠ 0 at hn
  have hv := ht (‖h‖⁻¹ • h) (unit_norm hn)
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn), hs] at hv
  rw [zero_add, dist_zero_right, Real.norm_of_nonneg (by
    unfold squaredError
    exact integral_nonneg fun _ => sq_nonneg _)]
  simpa only [div_eq_inv_mul] using hv
end Dust.Force
#print axioms Dust.Force.normalized_eventually
#print axioms Dust.Force.normalized_limit
