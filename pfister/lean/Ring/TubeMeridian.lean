import Ring.TubeMatter

noncomputable section
open Filter Topology Dust.Finite Dust.Clock
namespace Dust.Spectral.Spatial
variable {s r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY}

private theorem meridian_cylinder (ε : ℝ) (Y : XY → XY) (a : XY) :
    atMeridian ε Y a = cylinder ![1 + ε * (deform Y a).1, ε * (deform Y a).2] 0 := by
  ext i
  fin_cases i <;> simp [atMeridian,cylinder]

/-- The moving meridian is the image of the reference meridian on the whole collar. -/
theorem tube_meridian (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hw : TubeLabels hs x u ε W) :
    ∀ᶠ y in 𝓝 x, ∀ a, rad a ≤ 2 →
      movedPoint (canonicalChart hs) (u y) (atMeridian ε (W x) a) =
        atMeridian ε (W y) a := by
  filter_upwards [hw] with y h
  intro a ha
  have h3 : rad a ≤ 3 := by linarith
  rw [h.2.2,meridian_cylinder,meridian_cylinder ε (W y),
    revolve_cylinder he.1 _ _ (meridian_positive hy he h3),hy.small.left a,
    revolve_cylinder he.1 _ _ (scaled_positive he h3)]

/-- Evaluate the new physical potential at the fixed meridian after pullback. -/
theorem tube_onRing (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hw : TubeLabels hs x u ε W) :
    ∀ᶠ y in 𝓝 x, ∀ a, rad a ≤ 2 → ∀ (b : SourceArray hs r) (i j : Index),
      onRing ε (W y) (physicalBranch hs r (u y) b) a i j =
        pulledNewton hs (u y) (b i j).val.1 (atMeridian ε (W x) a) := by
  filter_upwards [tube_meridian he hy hw] with y h
  intro a ha b i j
  rw [onRing,Function.comp_apply,← h a ha]
  rfl

end Dust.Spectral.Spatial
