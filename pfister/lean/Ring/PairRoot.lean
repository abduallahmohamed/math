import Ring.MovingPair

noncomputable section
open scoped ContDiff Topology
open Filter
namespace Dust.Spectral

/-- Solve the normalized square equation in the Banach algebra. Uniform proximity
to the unit selects the positive branch simultaneously at every moving pair. -/
theorem pair_root : ∃ R : pairAmp → pairAmp, R 1 = 1 ∧ ContDiffAt ℝ ∞ R 1 ∧
    ∀ᶠ A in 𝓝 (1 : pairAmp), ∀ p : movingPair, R A p = (Real.sqrt (A p))⁻¹ := by
  let F : pairAmp × pairAmp → pairAmp :=
    fun z => (1/2 : ℝ) • (z.2 * z.2 * z.1 - 1)
  have smooth : ContDiffAt ℝ ∞ F (1,1) := by unfold F; fun_prop
  have hz : F (1,1) = 0 := by simp [F]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have H := (smooth.differentiableAt hn).hasFDerivAt.comp (1 : pairAmp)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (1 : pairAmp) (1 : pairAmp))
  have D : HasFDerivAt (F ∘ fun y => (1, y)) (ContinuousLinearMap.id ℝ pairAmp) 1 := by
    have d := hasFDerivAt_id (𝕜 := ℝ) (1 : pairAmp)
    have h := ((d.mul d).sub_const 1).const_smul (1/2 : ℝ)
    convert h using 1
    · ext x p
      simp [F]
    · ext x p
      simp
      ring
  have inv : ((fderiv ℝ F (1,1)).comp
      (ContinuousLinearMap.inr ℝ pairAmp pairAmp)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ pairAmp, D.unique H⟩
  let R := smooth.implicitFunction hn inv
  have hr : R 1 = 1 := smooth.implicitFunction_apply_self hn inv
  have hs : ContDiffAt ℝ ∞ R 1 := smooth.contDiffAt_implicitFunction hn inv
  refine ⟨R,hr,hs,?_⟩
  have ht : Tendsto R (𝓝 1) (𝓝 1) := by simpa only [hr] using hs.continuousAt.tendsto
  have he : ∀ᶠ A in 𝓝 (1 : pairAmp), F (A,R A) = 0 := by
    simpa only [hz] using smooth.eventually_apply_implicitFunction hn inv
  filter_upwards [he, ht.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with A ha hb
  intro p
  have hy := ((R A - 1).norm_coe_le_norm p).trans_lt
    (show ‖R A - 1‖ < 1 by rw [← dist_eq_norm]; exact hb)
  change ‖R A p - 1‖ < 1 at hy
  rw [Real.norm_eq_abs, abs_lt] at hy
  have hpos : 0 ≤ R A p := by linarith
  have heq := congrArg (fun u : pairAmp => u p) ha
  simp [F] at heq
  have hmul : (R A p)^2 * A p = 1 := by nlinarith
  apply eq_inv_of_mul_eq_one_left
  have hroot := congrArg Real.sqrt hmul
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos, Real.sqrt_one] at hroot

end Dust.Spectral
