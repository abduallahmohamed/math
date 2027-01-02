import Ring.SpatialChartLift
import Ring.MoveLaw
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem force_representative (h : 3/2 < s) (L : SpaceChange E) :
    ∀ᶠ w in 𝓝 (0:E), ∀ (b : spatialAmp) (z : Vec),
      fields s z = fields 0 (forceCoords L (w,b)) →
      ∀ k (p : Domain), sobolevEmbed h (z k) p = (pulledGrad L w b k p.ofLp : ℂ) := by
  filter_upwards [moving_toCoeff L,moving_physical L] with w hw hp
  intro b z hz k
  have he : lower (by linarith : 0 ≤ s) (z k) = forceCoords L (w,b) k := by
    apply represent_injective 0
    rw [lower_spec]
    exact congrFun hz k
  have ha := lower_zero_ae h (z k)
  rw [he] at ha
  have hc : Continuous (pulledGrad L w b k) :=
    (partial_continuous (hp b).1 k).comp (contDiff_id.add (L.smooth w)).continuous
  have ht : Continuous (fun p : Domain => (pulledGrad L w b k p.ofLp : ℂ)) :=
    Complex.continuous_ofReal.comp (hc.comp (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 => ℝ)).continuous)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed h (z k)).continuous ht).mp
    (ha.symm.trans (hw b k)))

end Dust.Spectral.Spatial
