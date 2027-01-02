import Ring.SmallRecovery
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

theorem small_fixed_point {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {F : P × E → E} {z : P → E} (h : ContDiffAt ℝ ∞ F (0,0))
    (ht : Tendsto z (𝓝 0) (𝓝 0)) (he : ∀ᶠ p in 𝓝 0, F (p,z p) = z p)
    (hd : ‖fderiv ℝ (fun x => F (0,x)) 0‖ < 1) :
    ContDiffAt ℝ ∞ z 0 := by
  let R := fun y : P × E => y.2 - F y
  have hr : ContDiffAt ℝ ∞ R (0,0) := contDiffAt_snd.sub h
  have hz : R (0,0) = 0 := by
    have h₁ := (hr.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds ht))
    exact tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' (he.mono fun _ a => (sub_eq_zero.mpr a.symm).symm))
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let T := fderiv ℝ (fun x => F (0,x)) 0
  have hu : IsUnit (1 - T) := (Units.oneSub T hd).isUnit
  obtain ⟨hi,hs⟩ := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  have H := (hr.differentiableAt hn).hasFDerivAt.comp 0
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:P) (0:E))
  have hf : DifferentiableAt ℝ (fun x => F (0,x)) 0 :=
    (h.differentiableAt hn).comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:P) (0:E)).differentiableAt
  have D : HasFDerivAt (R ∘ fun x => (0,x)) (1-T) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0:E)).sub hf.hasFDerivAt
  have inv : ((fderiv ℝ R (0,0)).comp (ContinuousLinearMap.inr ℝ P E)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (1-T) (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs),D.unique H⟩
  apply (hr.contDiffAt_implicitFunction hn inv).congr_of_eventuallyEq
  filter_upwards [(tendsto_id.prodMk_nhds ht).eventually
    (hr.eventually_apply_eq_iff_implicitFunction hn inv), he] with p hp hpe
  exact (hp.mp (by rw [hz]; exact sub_eq_zero.mpr hpe.symm)).symm

end Dust.Spectral.Spatial
