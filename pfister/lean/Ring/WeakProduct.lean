import Ring.PhysicalPoisson

noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace Dust.Finite

variable {F G χ ψ : XY → ℝ} {R : ℝ}

theorem gradientPair_product (F G : XY → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hψ : ContDiff ℝ 1 ψ) (p : XY) :
    gradientPair F G (χ * ψ) p =
      χ p * gradientPair F G ψ p + ψ p * gradientPair F G χ p := by
  unfold gradientPair
  rw [fderiv_mul (hχ.differentiable one_ne_zero p) (hψ.differentiable one_ne_zero p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem compact_closedRegion (R : ℝ) : IsCompact (closedRegion R) := by
  refine (isCompact_closedBall (0 : XY) |R|).of_isClosed_subset
    (isClosed_le (show Continuous (fun p : XY => p.1^2+p.2^2) by fun_prop) continuous_const) ?_
  intro p hp
  change p.1^2+p.2^2 ≤ R^2 at hp
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor <;> nlinarith [sq_abs p.1,sq_abs p.2,sq_abs R,abs_nonneg R,sq_nonneg p.1,sq_nonneg p.2]

theorem integrableOn_gradientPair (hF : IntegrableOn F (closedRegion R))
    (hG : IntegrableOn G (closedRegion R)) (hψ : ContDiff ℝ 1 ψ) :
    IntegrableOn (gradientPair F G ψ) (closedRegion R) := by
  have dc (v : XY) : Continuous (fun p => fderiv ℝ ψ p v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hF.mul_continuousOn (dc (1,0)).continuousOn (compact_closedRegion R)).add
    (hG.mul_continuousOn (dc (0,1)).continuousOn (compact_closedRegion R))

theorem integrable_gradientPair_terms (hF : IntegrableOn F (closedRegion R))
    (hG : IntegrableOn G (closedRegion R)) (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → χ p = 0) :
    Integrable (fun p => χ p * gradientPair F G ψ p) ∧
    Integrable (fun p => ψ p * gradientPair F G χ p) := by
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      ((integrableOn_gradientPair hF hG hψ).continuousOn_mul hχ.continuous.continuousOn
        (compact_closedRegion R))
    intro p hp
    by_contra h
    have ht : R^2 < p.1^2+p.2^2 := lt_of_not_ge h
    exact hp (by simp [hz p ht.le])
  · refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      ((integrableOn_gradientPair hF hG hχ).continuousOn_mul hψ.continuous.continuousOn
        (compact_closedRegion R))
    intro p hp
    by_contra h
    have hl : R^2 < p.1^2+p.2^2 := lt_of_not_ge h
    have c : Continuous (fun q : XY => q.1^2+q.2^2) := by fun_prop
    have ht : χ =ᶠ[𝓝 p] (fun _ => (0:ℝ)) :=
      (c.continuousAt.eventually (lt_mem_nhds hl)).mono fun q hq => hz q hq.le
    exact hp (by simp [gradientPair, ht.fderiv_eq (𝕜 := ℝ)])

theorem integral_gradientPair_product (hF : IntegrableOn F (closedRegion R))
    (hG : IntegrableOn G (closedRegion R)) (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → χ p = 0) :
    (∫ p, gradientPair F G (χ * ψ) p) =
      (∫ p, χ p * gradientPair F G ψ p) + ∫ p, ψ p * gradientPair F G χ p := by
  obtain ⟨ha,hb⟩ := integrable_gradientPair_terms hF hG hχ hψ hz
  rw [← integral_add ha hb]
  exact integral_congr_ae (ae_of_all _ (gradientPair_product F G hχ hψ))

theorem integrableOn_liftRadius (ε : ℝ) (hF : IntegrableOn F (closedRegion R)) :
    IntegrableOn (liftRadius ε F) (closedRegion R) :=
  hF.continuousOn_mul (show Continuous (fun p : XY => 1+ε*p.1) by fun_prop).continuousOn
    (compact_closedRegion R)

theorem WeakPair.localize {J : (XY → ℝ) → ℝ}
    (h : WeakPair R F G J) (hF : IntegrableOn F (closedRegion R))
    (hG : IntegrableOn G (closedRegion R)) (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → χ p = 0) :
    (∫ p, gradientPair (χ * F) (χ * G) ψ p) =
      J (χ * ψ) - ∫ p, ψ p * gradientPair F G χ p := by
  rw [eq_sub_iff_add_eq, ← h (χ * ψ) (hχ.mul hψ) (by intro p hp; simp [hz p hp]),
    integral_gradientPair_product hF hG hχ hψ hz]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [gradientPair,Pi.mul_apply]
  ring

end Dust.Finite
#print axioms Dust.Finite.integral_gradientPair_product
#print axioms Dust.Finite.WeakPair.localize
