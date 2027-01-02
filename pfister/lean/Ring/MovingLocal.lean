import Ring.MovingNewton
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def unweight (n : ℕ) : spatialAmp :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((1 + radial x)^n)⁻¹)
    (by
      apply Continuous.inv₀
      · exact (continuous_const.add radial_cont).pow n
      · intro x
        have := radius_nn x
        change (1 + radial x)^n ≠ 0
        positivity) 1 (by
      intro x
      have := radius_nn x
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

theorem unweight_cancel (n : ℕ) (x : Space) (t : ℝ) :
    unweight n x * ((1 + radial x)^n * t) = t := by
  have := radius_nn x
  exact inv_mul_cancel_left₀ (by positivity : (1 + radial x)^n ≠ 0) t

variable (μ : Measure Space) [IsFiniteMeasure μ] (L : SpaceChange E)

def localNewton (p : E × spatialAmp) : Lp ℝ 2 μ :=
  BoundedContinuousFunction.toLp 2 μ ℝ (unweight 1 * movingNewton L p)

def localGradient (k : Fin 3) (p : E × spatialAmp) : Lp ℝ 2 μ :=
  BoundedContinuousFunction.toLp 2 μ ℝ (unweight 2 * movingGradient L k p)

theorem localNewton_smooth (b : spatialAmp) :
    ContDiffAt ℝ ∞ (localNewton μ L) (0,b) := by
  have := movingNewton_smooth L b
  unfold localNewton
  fun_prop

theorem localGradient_smooth (k : Fin 3) (b : spatialAmp) :
    ContDiffAt ℝ ∞ (localGradient μ L k) (0,b) := by
  have := movingGradient_smooth L k b
  unfold localGradient
  fun_prop

theorem local_physical :
    ∀ᶠ v in 𝓝 (0:E), ∀ b : spatialAmp,
      localNewton μ L (v,b) =ᵐ[μ] physicalNewton (movingDensity L v b) ∘ movedPoint L v ∧
      ∀ k : Fin 3, localGradient μ L k (v,b) =ᵐ[μ]
        partialD k.succ (physicalNewton (movingDensity L v b)) ∘ movedPoint L v := by
  filter_upwards [moving_physical L] with v h
  intro b
  constructor
  · refine (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ _).trans (Eventually.of_forall ?_)
    intro x
    rw [mul_apply,((h b).2 x).1]
    simpa only [pow_one,Function.comp_apply] using unweight_cancel 1 x
      (physicalNewton (movingDensity L v b) (movedPoint L v x))
  intro k
  refine (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ _).trans (Eventually.of_forall ?_)
  intro x
  rw [mul_apply,((h b).2 x).2 k]
  exact unweight_cancel 2 x _

end Dust.Spectral
