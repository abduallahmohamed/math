import Ring.PhysicalPiola
import Ring.ForceRepresentative
import Ring.SpatialChartRep
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ} {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem ceiling_bound (hs : 3/2 < s-1) : s ≤ 2*(⌈s⌉₊ : ℝ) := by
  linarith [Nat.le_ceil s]

def forceHs (hs : 3/2 < s-1) (L : SpaceChange E) (q : E →L[ℝ] Vec)
    (p : E × spatialAmp × Coeff) :=
  forceLift hs (ceiling_bound hs) (q p.1,forceCoords L (p.1,p.2.1),p.2.2)

theorem forceHs_smooth (hs : 3/2 < s-1) (L : SpaceChange E) (q : E →L[ℝ] Vec)
    (b : spatialAmp) (x : Coeff) :
    ContDiffAt ℝ ∞ (forceHs hs L q) (0,b,x) := by
  let K := fun p : E × spatialAmp × Coeff => (q p.1,forceCoords L (p.1,p.2.1),p.2.2)
  have hf : ContDiffAt ℝ ∞ (fun p : E × spatialAmp × Coeff =>
      forceCoords L (p.1,p.2.1)) (0,b,x) :=
    (forceCoords_smooth L b).comp (f := fun p : E × spatialAmp × Coeff => (p.1,p.2.1))
      (0,b,x) (by fun_prop)
  have hk : ContDiffAt ℝ ∞ K (0,b,x) := by unfold K; fun_prop
  have ht : ContDiffAt ℝ ∞ (forceLift hs (ceiling_bound hs)) (K (0,b,x)) := by
    simp only [K,map_zero]
    exact forceLift_smooth hs _ _ _
  exact ht.comp _ hk

theorem forceHs_eq (hs : 3/2 < s-1) (L : SpaceChange E) (q : E →L[ℝ] Vec)
    (hq : ∀ w i (p : Domain), sobolevEmbed (show 3/2 < s by linarith) (q w i) p =
      (L.u w p.ofLp i : ℂ)) :
    ∀ᶠ w in 𝓝 (0:E), ∀ (b : spatialAmp) (x : Coeff), SourceRep hs x b →
      ∀ k (p : Domain), sobolevEmbed (show 3/2 < s by linarith) (forceHs hs L q (w,b,x) k) p =
        (partialD k.succ (physicalNewton (movingDensity L w b)) (movedPoint L w p.ofLp) : ℂ) := by
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa using q.continuous.tendsto 0
  filter_upwards [physical_piola hs L,force_representative (show 3/2 < s by linarith) L,
    ht.eventually (forceLift_eq hs (ceiling_bound hs))] with w hp hr hf
  intro b x hx
  have ha := hp (q w) x b (chart_of_values hs L w (q w) (hq w)) hx
  exact hr b (forceHs hs L q (w,b,x)) (hf _ _ ha)

end Dust.Spectral.Spatial
