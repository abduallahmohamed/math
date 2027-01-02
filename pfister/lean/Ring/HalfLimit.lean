import Ring.HalfBound
import Ring.HalfPoint
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

theorem half_limit (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (k : Fin 3) (x : Space) {u : ℝ → Space} (hu : Tendsto u (𝓝[≠] (0:ℝ)) (𝓝 0))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[≠] (0:ℝ)) (𝓝[≠] 0)) :
    (∀ᶠ t in 𝓝[≠] (0:ℝ), Integrable (fun z => halfSlope (axisStep k) (s t) z * b (x + u t - z))) ∧
    Tendsto (fun t => ∫ z, halfSlope (axisStep k) (s t) z * b (x + u t - z))
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ z, (-fluxKernel k z / 2) * b (x-z))) := by
  obtain ⟨g,hi,hg⟩ := half_bound hc hb k x hu s
  refine ⟨hg.mono (fun t ht => hi.mono' (half_measurable mb _ _ _).aestronglyMeasurable ht),?_⟩
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun t => (half_measurable mb _ _ _).aestronglyMeasurable) hg hi ?_
  filter_upwards [Measure.ae_ne volume (0 : Space)] with z hz
  have ht := ((hu.const_add x).sub_const z)
  rw [add_zero] at ht
  exact ((half_point k hz).comp hs).mul ((mb.tendsto _).comp ht)
end Dust.Spectral
