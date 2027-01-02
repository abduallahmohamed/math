import Ring.StateLinear
import Ring.StateProjection
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {t : ℝ} {h : 1 < s} {k : 1 < t}

theorem stateOutput_deriv {M : StateMap h} {y : ℝ × StateAt h}
    (hd : DifferentiableAt ℝ M y) :
    HasFDerivAt (fun z => mirrorIn h (M (y.1,z))) (stateOutput h M y) y.2 :=
  (mirrorIn h).toContinuousLinearMap.hasFDerivAt.comp y.2
    (hd.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2))

theorem linear_transfer (l : t ≤ s) {M : StateMap h} {N : StateMap k}
    {y : ℝ × StateAt h} (hd : DifferentiableAt ℝ M y)
    (hd' : DifferentiableAt ℝ N (stateProjection h k l y))
    (hi : (stateLinear h M y).IsInvertible)
    (hi' : (stateLinear k N (stateProjection h k l y)).IsInvertible)
    (he : ∀ᶠ p in 𝓝 y, lowerOutput h k l (mirrorIn h (M p)) =
      mirrorIn k (N (stateProjection h k l p))) :
    InverseGain h k l (stateOutput k N (stateProjection h k l y)) := by
  obtain ⟨P,hP⟩ := hi
  obtain ⟨Q,hQ⟩ := hi'
  apply inverse_gain h k l (stateOutput h M y) _ P Q
  · intro v
    unfold stateOutput
    rw [← hP]
    rfl
  · intro v
    unfold stateOutput
    rw [← hQ]
    rfl
  have ht : Tendsto (fun z => (y.1,z)) (𝓝 y.2) (𝓝 y) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₁ := (lowerOutput h k l).hasFDerivAt.comp y.2 (stateOutput_deriv hd)
  have h₂ := (stateOutput_deriv hd').comp y.2 (Dust.Spectral.lowerMotion h k l).hasFDerivAt
  intro v
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq (ht.eventually he))) v

end Dust.Spectral.Spatial
