import Ring.NewtonSplit

open MeasureTheory Filter Topology
namespace Dust.Spectral

/-- The far region eventually contains every fixed source point. Its scaled
kernel is uniformly bounded, so an integrable source suffices here. -/
theorem farPart_limit {n : ℕ} {K b A : Space → ℝ}
    (mk : Measurable K) (mb : Measurable b) (ib : Integrable b)
    (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n) (ha : ∀ x, |A x| ≤ 1)
    (hl : ∀ y, Tendsto (fun x => radial x ^ n * K (x-y) - A x)
      (comap radial atTop) (𝓝 0)) :
    Tendsto (fun x => radial x ^ n * (∫ y, farPart K b x y) - A x * (∫ y, b y))
      (comap radial atTop) (𝓝 0) := by
  have hm (x : Space) : Measurable (farPart K b x) := by
    have hs : Measurable (fun y : Space => x-y) := measurable_const.sub measurable_id
    exact Measurable.ite (measurableSet_lt (radial_cont.measurable.comp hs)
      radial_cont.measurable) measurable_const ((mk.comp hs).mul mb)
  have hb (x y : Space) : ‖radial x ^ n * farPart K b x y‖ ≤ 2^n * |b y| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (radius_nn x) n)]
    exact farPart_bound n hk x y
  have hi (x : Space) : Integrable (fun y => radial x ^ n * farPart K b x y) :=
    (ib.abs.const_mul ((2 : ℝ)^n)).mono'
      (measurable_const.mul (hm x)).aestronglyMeasurable (Eventually.of_forall (hb x))
  let F := fun x y => radial x ^ n * farPart K b x y - A x * b y
  refine Tendsto.congr' (f₁ := fun x => ∫ y, F x y) (Eventually.of_forall ?_) ?_
  · intro x
    dsimp only [F]
    rw [integral_sub (hi x) (ib.const_mul (A x)), integral_const_mul, integral_const_mul]
  rw [← integral_zero (μ := (volume : Measure Space)) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun y => (2^n + 1) * |b y|) (Eventually.of_forall fun x =>
      ((hi x).sub (ib.const_mul (A x))).aestronglyMeasurable) ?_ (ib.abs.const_mul _) ?_
  · refine Eventually.of_forall fun x => Eventually.of_forall fun y => ?_
    unfold F
    rw [add_mul]
    apply (norm_sub_le _ _).trans
    refine add_le_add (hb x y) ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (ha x) (abs_nonneg _)
  · refine Eventually.of_forall fun y => ?_
    have ht := (hl y).mul_const (b y)
    rw [zero_mul] at ht
    refine ht.congr' ?_
    have hr : Tendsto radial (comap radial atTop) atTop := tendsto_comap
    filter_upwards [hr.eventually (eventually_ge_atTop (2 * radial y))] with x hx
    have hy : radial y ≤ radial (x-y) := by
      linarith [(abs_le.mp (radial_abs_sub x y)).1]
    unfold F farPart
    rw [ite_eq_right hy.not_gt, sub_mul, mul_assoc]

end Dust.Spectral
