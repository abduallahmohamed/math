import Ring.ShellAlgebra

noncomputable section
open MeasureTheory Set Dust.Finite Dust.Spectral Dust.Spin
namespace Dust.Clock
set_option maxHeartbeats 1100000

theorem flat_force (x : XY) (hx : x ∈ closedRegion 2) :
    signedField 0 (closedRegion (3/2)) density (flatPart 1 0) x = speedSq x * x.1 ∧
    signedField 0 (closedRegion (3/2)) density (flatPart 0 1) x = speedSq x * x.2 := by
  obtain ⟨hf,hx'⟩ := flat_sample x hx 1 0
  obtain ⟨hg,hy'⟩ := flat_sample x hx 0 1
  let f := fun y : XY => density y * flatPart 1 0 y (x.1-y.1) (x.2-y.2)
  let g := fun y : XY => density y * flatPart 0 1 y (x.1-y.1) (x.2-y.2)
  have h₁ : Integrable (fun y => (f y : ℂ)) := hf.ofReal
  have h₂ : Integrable (fun y => (g y : ℂ) * Complex.I) := hg.ofReal.mul_const _
  have hs : cForce x = fun y => (f y : ℂ) - (g y : ℂ) * Complex.I := funext (cForce_split x)
  have hi : Integrable (cForce x) := by rw [hs]; exact h₁.sub h₂
  have he : (∫ y, cForce x y) = (mass normalizedWeight ‖asC x‖ : ℂ) * (asC x)⁻¹ := by
    rw [shell_polar hi,← enclosed_integral]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume ‖asC x‖)] with r hr hn
    simp only [cForce_circle x (show 0 < r from hr),intervalIntegral.integral_const_mul,
      shell_mean (asC x) hr hn.symm]
  rw [hs,integral_sub h₁ h₂,integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal,mass_vector] at he
  rw [hx',hy']
  have ha := congrArg Complex.re he
  have hb := congrArg Complex.im he
  exact ⟨by simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,mul_zero,zero_mul,sub_zero] using ha,
    by simpa using hb⟩

theorem center_integral :
    ∫ x : XY, density x * x.1 = 0 := by
  let f := fun x : XY => density x * x.1
  have he : (fun x => f (-x)) = fun x => -f x := by
    funext x
    simp [f,density,rad]
  have ht := integral_neg_eq_self f volume
  rw [he,integral_neg] at ht
  change ∫ x, f x = 0
  linarith

lemma center_integrable : Integrable (fun x : XY => density x * x.1) := by
  have hc := HasCompactSupport.of_support_subset_isCompact (compact_closedRegion (3/2)) density_support
  exact (density_smooth.continuous.mul continuous_fst).integrable_of_hasCompactSupport hc.mul_right

theorem center_disk :
    (∫ x in {x : XY | x.1^2+x.2^2 < 4}, density x * x.1) = 0 := by
  have hs : MeasurableSet {x : XY | x.1^2+x.2^2 < 4} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have ht : Function.support (fun x : XY => density x * x.1) ⊆ {x : XY | x.1^2+x.2^2 < 4} := by
    intro x hx
    have h : x.1^2+x.2^2 ≤ (3/2:ℝ)^2 :=
      density_support (show x ∈ Function.support density from fun hz => hx (by simp [hz]))
    change x.1^2+x.2^2 < 4
    linarith
  rw [← integral_indicator hs, indicator_eq_self.mpr ht, center_integral]

lemma turn_id :
    turnD (turnD Prod.fst) = -(Prod.fst : XY → ℝ) ∧
    turnD (turnD Prod.snd) = -(Prod.snd : XY → ℝ) := by
  have ha : turnD Prod.fst = -(Prod.snd : XY → ℝ) := by
    funext x
    rw [turnD,hasFDerivAt_fst.fderiv]
    rfl
  have hb : turnD Prod.snd = (Prod.fst : XY → ℝ) := by
    funext x
    rw [turnD,hasFDerivAt_snd.fderiv]
    rfl
  rw [ha,hb,ha]
  refine ⟨?_,rfl⟩
  funext x
  rw [turnD,hasFDerivAt_snd.neg.fderiv]
  rfl

/-- Both components of (N) at zero thickness, zero spin and identity chart,
including the center and the vacuum annulus, with the translation constraint. -/
theorem flat_balance :
    (∀ x ∈ closedRegion 2,
      speedSq x * turnD (turnD Prod.fst) x +
        signedField 0 (closedRegion (3/2)) density (flatPart 1 0) x = 0 ∧
      speedSq x * turnD (turnD Prod.snd) x +
        signedField 0 (closedRegion (3/2)) density (flatPart 0 1) x = 0) ∧
    Integrable (fun x : XY => density x * x.1) ∧
    (∫ x in {x : XY | x.1^2+x.2^2 < 4}, density x * x.1) = 0 := by
  refine ⟨fun x hx => ?_,center_integrable,center_disk⟩
  rw [turn_id.1,turn_id.2,(flat_force x hx).1,(flat_force x hx).2]
  simp
end Dust.Clock
