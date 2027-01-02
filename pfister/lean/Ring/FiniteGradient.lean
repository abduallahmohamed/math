import Ring.LimitMotion
import Ring.FiniteSlice
noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1000000
variable {ε C : ℝ} {W : XY → XY}

lemma finite_density_decay (hb : DecaySource C (sourceLimit ε W)) :
    Continuous (limitDensity ε W) ∧
    ∀ y, |limitDensity ε W y| ≤ C / (8 * π) * massWeight y := by
  have hs : limitDensity ε W = fun y => sourceLimit ε W y 0 0 / (-8 * π) := by
    funext y
    simp only [sourceLimit,ite_true]
    field_simp
  rw [hs]
  refine ⟨(hb 0 0).1.div_const _,fun y => ?_⟩
  rw [abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 8),
    abs_of_pos pi_pos,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((hb 0 0).2 y) (by positivity)

private lemma finite_averaged_source
    (hs : ∀ g : Space → ℝ, (∀ θ x, g (spin θ x) = g x) →
      (∫ y, limitDensity ε W y * g y) = π * (∫ a, density a * g (atMeridian ε W a)))
    (hb : DecaySource C (sourceLimit ε W))
    {g : Space → ℝ} (hm : Measurable g) (hi : Integrable (fun y => limitDensity ε W y * g y)) :
    2 * (∫ y, limitDensity ε W y * g y) =
      π * (∫ a, density a * angularMean g (atMeridian ε W a)) := by
  rw [spin_average hi ((finite_density_decay hb).1.measurable.mul hm),
    ← hs (angularMean g) (angle_invariant (f:=g))]
  simp only [limit_axial,integral_const_mul,angularMean]

private lemma finite_averaged_flux
    (hs : ∀ g : Space → ℝ, (∀ θ x, g (spin θ x) = g x) →
      (∫ y, limitDensity ε W y * g y) = π * (∫ a, density a * g (atMeridian ε W a)))
    (hc : 0 ≤ C) (hb : DecaySource C (sourceLimit ε W))
    (p : XY) (k : Fin 3) (hk : k = 0 ∨ k = 2) :
    ε * (∫ y, fluxKernel k (atMeridian ε W p - y) * limitDensity ε W y) =
      signedField W (closedRegion (3/2)) density
        (radialPart ε (if k=0 then 1 else 0) (if k=2 then 1 else 0)) (deform W p) := by
  have hm : Measurable (polarFlux ε W p k) :=
    measurable_const.mul ((flux_measurable k).comp (measurable_const.sub measurable_id))
  obtain ⟨hm',hd⟩ := finite_density_decay hb
  have hi := newton_finite (n:=2) le_rfl (div_nonneg hc (by positivity)) (flux_measurable k)
    hm'.measurable (newton_flux_bound k) hd (atMeridian ε W p)
  have heq (y : Space) : limitDensity ε W y * polarFlux ε W p k y =
      π * ε * (fluxKernel k (atMeridian ε W p - y) * limitDensity ε W y) := by
    unfold polarFlux
    ring
  have hf : Integrable (fun y => limitDensity ε W y * polarFlux ε W p k y) := by
    simp_rw [heq]
    exact hi.const_mul _
  have ht := finite_averaged_source hs hb hm hf
  simp_rw [heq,polarFlux_mean ε W p _ k hk,mul_left_comm (density _) 2] at ht
  rw [integral_const_mul,integral_const_mul] at ht
  rw [force_label]
  apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
  linear_combination ht

lemma finite_limit_derivative (hc : 0 ≤ C) (hb : DecaySource C (sourceLimit ε W))
    (hdiff : Differentiable ℝ (fun z => limitMetric ε W z 0 0)) (x : Space) (k : Fin 3) :
    -(ε/2) * partialD k.succ (fun z => limitMetric ε W z 0 0) x =
      ε * (∫ y, fluxKernel k (x-y) * limitDensity ε W y) := by
  unfold limitMetric
  rw [poisson_partial hc hb 0 0 hdiff]
  simp only [sourceLimit,ite_true,mul_left_comm (fluxKernel k _) (-8 * π),integral_const_mul]
  field_simp
  ring

theorem finite_gradient (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W)
    (hd : ContDiff ℝ 1 (deform W)) (hp : ∀ p, rad p < 1 → 0 < areaAt W p)
    {C : ℝ} (hc : 0 ≤ C) (hb : DecaySource C (sourceLimit ε W))
    (hdiff : Differentiable ℝ (fun z => limitMetric ε W z 0 0)) (p : XY) :
    (-(ε/2) * partialD 1 (fun z => limitMetric ε W z 0 0) (atMeridian ε W p),
      -(ε/2) * partialD 3 (fun z => limitMetric ε W z 0 0) (atMeridian ε W p)) =
      ringField ε W p := by
  have hf := finite_averaged_flux (finite_weighted_slice he hw hd hp) hc hb p
  have hu := finite_limit_derivative hc hb hdiff (atMeridian ε W p)
  apply Prod.ext
  · simpa [ringField] using ((hu 0).trans (hf 0 (Or.inl rfl)))
  · simpa [ringField] using ((hu 2).trans (hf 2 (Or.inr rfl)))

end Dust.Spectral.Spatial
