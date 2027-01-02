import Ring.AveragedFlux
import Ring.TrialFamily
noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {ε t : ℝ} {W : XY → XY}

lemma limit_derivative (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (x : Space) (k : Fin 3) :
    -(ε/2) * partialD k.succ (fun z => limitMetric ε W z 0 0) x =
      ε * (∫ y, fluxKernel k (x-y) * limitDensity ε W y) := by
  obtain ⟨C,hc,hb⟩ := limit_source_decay he hw
  unfold limitMetric
  rw [poisson_partial hc hb 0 0 ((limitMetric_smooth he hw 0 0).differentiable (by simp))]
  simp only [sourceLimit,ite_true,mul_left_comm (fluxKernel k _) (-8 * π),integral_const_mul]
  field_simp
  ring

theorem limit_gradient (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W) (p : XY) :
    (-(ε/2) * partialD 1 (fun z => limitMetric ε W z 0 0) (atMeridian ε W p),
      -(ε/2) * partialD 3 (fun z => limitMetric ε W z 0 0) (atMeridian ε W p)) =
      ringField ε W p := by
  apply Prod.ext
  · simpa [ringField] using ((limit_derivative he hw (atMeridian ε W p) 0).trans
      (averaged_flux he hw p 0 (Or.inl rfl)))
  · simpa [ringField] using ((limit_derivative he hw (atMeridian ε W p) 2).trans
      (averaged_flux he hw p 2 (Or.inr rfl)))

theorem limit_motion (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hn : NewtonSmooth ε t W) : MotionLaw 0 ε t W (limitMetric ε W) := by
  intro a ha
  have hr : 0 < radiusAt ε W a := meridian_positive hw he (a:=a) (by linarith)
  apply (regularMotion_zero he.1 hn.2.2.2.1.le hr (limit_gradient he hw a)).mpr
  apply hn.2.2.2.2.1 a
  change a.1^2 + a.2^2 ≤ (2:ℝ)^2
  unfold rad at ha
  nlinarith [Real.sq_sqrt (show 0 ≤ a.1^2 + a.2^2 by positivity),Real.sqrt_nonneg (a.1^2+a.2^2)]

theorem coupled_limit :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ t W, NewtonSmooth ε t W ∧ BaselineChart W ∧
      let U := limitMetric ε W
      let B := sourceLimit ε W
      (∀ i j, ContDiff ℝ ∞ (fun x => U x i j)) ∧
      (∀ i j x, spaceLap (fun y => U y i j) x = B x i j) ∧
      MotionLaw 0 ε t W U ∧ FarExpansion U B ∧ farMass B = π := by
  filter_upwards [coordinate_branch univ univ_mem] with ε he
  obtain ⟨hi,z,_,_,_,_,_,_,_,_,W,hw,_,hn,_⟩ := he
  exact ⟨z.2,W,hn,hw,limitMetric_smooth hi hw,limitMetric_poisson hi hw,
    limit_motion hi hw hn,limitMetric_expansion hi hw,farMass_limit hi hw⟩

end Dust.Spectral
