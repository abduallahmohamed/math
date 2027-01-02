import Ring.HalfTurn

noncomputable section
open scoped BoundedContinuousFunction
open Set Real Filter Metric Topology
namespace Dust.Spectral

private lemma arc_extend_cont (f : ArcPath) : Continuous (pathExtend f) :=
  f.continuous.comp continuous_projIcc

private lemma arc_integral_cont (f : ArcPath) :
    Continuous (fun t : ℝ => ∫ s in (0:ℝ)..t, pathExtend f s) := by
  have hc := arc_extend_cont f
  exact continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

private def arcIntegral : ArcPath →ₗ[ℝ] ArcPath where
  toFun f := ⟨fun t => ∫ s in (0:ℝ)..t.val, pathExtend f s,
    (arc_integral_cont f).comp continuous_subtypeVal⟩
  map_add' f g := ContinuousMap.ext fun _ =>
    intervalIntegral.integral_add ((arc_extend_cont f).intervalIntegrable _ _)
      ((arc_extend_cont g).intervalIntegrable _ _)
  map_smul' c f := ContinuousMap.ext fun _ => intervalIntegral.integral_smul c (pathExtend f)

private lemma arc_integral_bound {f : ArcPath} (hf : ‖f‖ ≤ 1) (a b : ℝ) :
    ‖∫ s in a..b, pathExtend f s‖ ≤ |b - a| := by
  simpa only [one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := pathExtend f) (C := 1) (fun _ _ => (f.norm_coe_le_norm _).trans hf))

/-- The unit ball maps to paths bounded by π with Lipschitz constant one. -/
theorem arc_primitive :
    ∃ J : ArcPath →L[ℝ] ArcPath, IsCompactOperator J ∧
      ∀ (f : ArcPath) (t : ArcTime), (J f) t = ∫ s in (0:ℝ)..t.val, pathExtend f s := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact ArcTime OrbitState
  let A := (e ∘ arcIntegral) '' {f : ArcPath | ‖f‖ ≤ 1}
  have heq (f : ArcPath) (t : ArcTime) :
      (e (arcIntegral f)) t = ∫ s in (0:ℝ)..t.val, pathExtend f s := rfl
  have him : ∀ (g : ArcTime →ᵇ OrbitState) (t : ArcTime), g ∈ A →
      g t ∈ closedBall (0:OrbitState) π := by
    rintro _ t ⟨f,hf,rfl⟩
    rw [Function.comp_apply,heq,mem_closedBall,dist_zero_right]
    exact (arc_integral_bound hf 0 t.val).trans (by
      rw [sub_zero,abs_of_nonneg t.property.1]; exact t.property.2)
  have hequi : Equicontinuous ((↑) : A → ArcTime → OrbitState) := by
    intro t
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [ball_mem_nhds t hε] with u hu
    rintro ⟨_,f,hf,rfl⟩
    change dist (e (arcIntegral f) t) (e (arcIntegral f) u) < ε
    have hc := arc_extend_cont f
    rw [heq,heq,dist_eq_norm,intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    apply (arc_integral_bound hf u.val t.val).trans_lt
    rw [← Real.dist_eq,dist_comm]
    exact hu
  have ha := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) A him hequi
  have hk : IsCompactOperator arcIntegral := by
    refine ⟨_,ha.image e.symm.continuous,?_⟩
    filter_upwards [closedBall_mem_nhds (0:ArcPath) zero_lt_one] with f hf
    have hb : ‖f‖ ≤ 1 := by simpa [mem_closedBall] using hf
    exact ⟨e (arcIntegral f),subset_closure ⟨f,hb,rfl⟩,e.symm_apply_apply _⟩
  exact ⟨⟨arcIntegral,hk.continuous⟩,hk,fun _ _ => rfl⟩

end Dust.Spectral
