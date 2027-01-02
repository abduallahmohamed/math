import Ring.OpNorm
noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Type*} {l : Filter ι} [l.NeBot] {R : ℝ} {s : Set P}
    {A : ι → P → P →L[ℝ] Lp ℝ 2 (diskMeasure R)}
    {K : ι → P → P → DiskKernel} {J : P → P → DiskKernel}
    (ha : ∀ᶠ i in l, ∀ y ∈ s, ∀ v, ∀ᵐ p ∂diskMeasure R, A i y v p = ∫ q in ball 0 R, K i y v p q)
    (he : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ y ∈ s, ∀ v, ‖v‖ ≤ 1 →
      squaredError R (K i y v) (J y v) < η)
    (hj : ∀ y ∈ s, ∀ v, ‖v‖ ≤ 1 → MemLp (fun p => ∫ q in ball 0 R, J y v p q) 2 (diskMeasure R))

include ha he hj

/-- The candidate kernels need only define L² fields on the unit ball.
Linearity of the limiting operator follows by completeness in operator norm. -/
theorem uniform_operator_rep :
    ∃ B, TendstoUniformlyOn A B l s ∧ ∀ y ∈ s, ∀ v, ‖v‖ ≤ 1 →
      ∀ᵐ p ∂diskMeasure R, B y v p = ∫ q in ball 0 R, J y v p q := by
  let field (y : P) (hy : y ∈ s) (v : P) (hv : ‖v‖ ≤ 1) := (hj y hy v hv).toLp _
  have hclose (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ i in l, ∀ y, ∀ hy : y ∈ s, ∀ v, ∀ hv : ‖v‖ ≤ 1,
        dist (A i y v) (field y hy v hv) < δ := by
    filter_upwards [ha, he (δ^2) (by positivity)] with i hi h
    intro y hy v hv
    have e := h y hy v hv
    rw [squaredError_eq (hi y hy v) (hj y hy v hv).coeFn_toLp] at e
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le e
  have hc : UniformCauchySeqOn A l s := by
    intro u hu
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_uniformity_dist.mp hu
    have h := hclose (δ/4) (by positivity)
    filter_upwards [h.prod_mk h] with i hi
    intro y hy
    apply hsub
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hδ)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hδ).le
    intro v hv
    rw [sub_apply, ← dist_eq_norm]
    refine (dist_triangle_right _ _ (field y hy v hv.le)).trans ?_
    linarith only [hi.1 y hy v hv.le, hi.2 y hy v hv.le]
  let B := fun y => (l.map (fun i => A i y)).lim
  have ht : TendstoUniformlyOn A B l s :=
    hc.tendstoUniformlyOn_of_tendsto fun _ hy => (hc.cauchy_map hy).le_nhds_lim
  refine ⟨B,ht,?_⟩
  intro y hy v hv
  have hvlim : Tendsto (fun i => A i y v) l (𝓝 (B y v)) :=
    (ContinuousLinearMap.apply ℝ (Lp ℝ 2 (diskMeasure R)) v).continuous.continuousAt.tendsto.comp
      (ht.tendsto_at hy)
  have hfield : Tendsto (fun i => A i y v) l (𝓝 (field y hy v hv)) :=
    Metric.tendsto_nhds.mpr fun δ hδ => (hclose δ hδ).mono fun _ h => h y hy v hv
  rw [tendsto_nhds_unique hvlim hfield]
  exact (hj y hy v hv).coeFn_toLp

theorem uniform_operator_limit : ∃ B, TendstoUniformlyOn A B l s := by
  obtain ⟨B,hB,_⟩ := uniform_operator_rep ha he hj
  exact ⟨B,hB⟩

end Dust.Force
#print axioms Dust.Force.uniform_operator_limit
#print axioms Dust.Force.uniform_operator_rep
