import Ring.TubeRelative
import Ring.MatterSupport
import Ring.QuadraticSources

noncomputable section
open Filter Topology Set Dust.Finite Dust.Clock
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s ε r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lift a Sobolev representation of the relative tube displacement to the
real motion space used by the moving Poisson operator. -/
theorem tube_motion (hs : 3/2 < s-1) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hr : 8 ≤ r)
    {x : E} {W : E → XY → XY} (hy : BaselineChart (W x))
    (hw : ∀ᶠ y in 𝓝 x, ∀ z, 3 < rad z → W y z = 0)
    {A : E → Vec} (ha : ContDiffAt ℝ ∞ A x)
    (hA : ∀ᶠ y in 𝓝 x, ∀ i (p : Domain),
      sobolevEmbed (show 3/2 < s by linarith) (A y i) p =
        (variation ε (W y - W x) (revolve ε (undo (W x)) p.ofLp) i : ℂ)) :
    ∃ u, LocalMotion hs r x u ∧ ∀ᶠ y in 𝓝 x, ∀ p,
      movedPoint (canonicalChart hs) (u y) p =
        revolve ε (deform (W y)) (revolve ε (undo (W x)) p) := by
  classical
  let ht : 3/2 < s := by linarith
  let u : E → Motion hs := fun y => if h : A y ∈ realVec ht then ⟨A y,h⟩ else 0
  have hu : ∀ᶠ y in 𝓝 x, (u y).val = A y := by
    filter_upwards [hA] with y hy'
    have hm : A y ∈ realVec ht := by
      intro i p
      rw [hy' i p,Complex.ofReal_im]
    simp [u,hm]
  have hd : ContDiffAt ℝ ∞ u x := by
    apply smooth_closed_range (realVec ht).subtypeₗᵢ
    exact ha.congr_of_eventuallyEq hu
  have hz : u x = 0 := by
    apply Subtype.ext
    rw [hu.self_of_nhds]
    funext i
    apply sobolevEmbed_injective ht
    apply BoundedContinuousFunction.ext
    intro p
    simp [hA.self_of_nhds i p]
  have hv : ∀ᶠ y in 𝓝 x, ∀ p, (canonicalChart hs).u (u y) p =
      revolve ε (deform (W y)) (revolve ε (undo (W x)) p) - p := by
    filter_upwards [hu,hA] with y huy hAy
    intro p
    rw [tube_relative he hy]
    funext i
    change (sobolevEmbed ht ((u y).val i) (WithLp.toLp 2 p)).re = _
    rw [huy,hAy,Complex.ofReal_re]
  refine ⟨u,⟨hd,hz,?_⟩,?_⟩
  · filter_upwards [hv,hw] with y hvy hwy
    intro p hp
    rw [hvy,tube_relative_outside he hy hwy (fun h => by linarith [fixedBox_radial_lt h])]
  filter_upwards [hv] with y hvy
  intro p
  rw [movedPoint,hvy,add_sub_cancel]

end Dust.Spectral.Spatial
