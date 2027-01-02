import Ring.NewtonRegular
import Ring.MoveUniform
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Real

def physicalNewton (b : Space → ℝ) (x : Space) := -rawPotential b x / (4*π)

def movingNewton (L : SpaceChange E) (p : E × spatialAmp) : spatialAmp :=
  (-1/(4*π)) • movingPotential L p.1 p.2

def movingGradient (L : SpaceChange E) (k : Fin 3) (p : E × spatialAmp) : spatialAmp :=
  (1/(4*π)) • movingFlux L k p.1 p.2

theorem movingNewton_smooth (L : SpaceChange E) (b : spatialAmp) :
    ContDiffAt ℝ ∞ (movingNewton L) (0,b) :=
  (contDiffAt_const (c := (-1/(4*π) : ℝ))).smul (movingPotential_smooth L b)

theorem movingGradient_smooth (L : SpaceChange E) (k : Fin 3) (b : spatialAmp) :
    ContDiffAt ℝ ∞ (movingGradient L k) (0,b) :=
  (contDiffAt_const (c := (1/(4*π) : ℝ))).smul (movingFlux_smooth L k b)

theorem moving_physical (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ b : spatialAmp,
      ContDiff ℝ 1 (physicalNewton (movingDensity L v b)) ∧
      ∀ x, movingNewton L (v,b) x =
        (1 + radial x) * physicalNewton (movingDensity L v b) (movedPoint L v x) ∧
      ∀ k : Fin 3, movingGradient L k (v,b) x =
        (1 + radial x)^2 * partialD k.succ (physicalNewton (movingDensity L v b))
          (movedPoint L v x) := by
  filter_upwards [movingPotential_eq L,movingFlux_eq L,moving_decay L] with v hp hf hd
  intro b
  obtain ⟨mb,C,hc,hb⟩ := hd b
  have hs : ContDiff ℝ 1 (physicalNewton (movingDensity L v b)) :=
    (raw_c1 hc mb hb).neg.div_const (4*π)
  refine ⟨hs, fun x => ⟨?_,fun k => ?_⟩⟩
  · change (-1/(4*π)) * movingPotential L v b x = _
    rw [hp,physicalNewton]
    ring
  · have h := rawPotential_line hc mb hb (movedPoint L v x) k
    unfold HasLineDerivAt at h
    have he := h.neg.div_const (4*π)
    rw [neg_neg] at he
    have eq : partialD k.succ (physicalNewton (movingDensity L v b)) (movedPoint L v x) = _ :=
      ((hs.differentiable one_ne_zero _).hasFDerivAt.hasLineDerivAt (axisStep k)).unique he
    change (1/(4*π)) * movingFlux L k v b x = _
    rw [hf,eq]
    ring

end Dust.Spectral
