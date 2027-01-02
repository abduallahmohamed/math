import Ring.TubeMotion
import Ring.TubeCoordinates

noncomputable section
open MeasureTheory Filter Topology Set Dust.Finite Dust.Clock
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s ε r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lift a Sobolev representation of the relative tube displacement to the
real motion space used by the moving Poisson operator. -/
theorem near_tube_motion (hs : 3/2 < s-1) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hr : 8 ≤ r)
    {x : E} {W : E → XY → XY} (hy : BaselineChart (W x))
    (hw : ∀ᶠ y in 𝓝 x, ∀ z, 3 < rad z → W y z = 0)
    {A : E → Vec} (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y)
    (hA : ∀ᶠ y in 𝓝 x, ∀ i (p : Domain),
      sobolevEmbed (show 3/2 < s by linarith) (A y i) p =
        (variation ε (W y - W x) (revolve ε (undo (W x)) p.ofLp) i : ℂ)) :
    ∃ u, LocalMotion hs r x u ∧ (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z) ∧
      ∀ᶠ y in 𝓝 x, ∀ p,
      movedPoint (canonicalChart hs) (u y) p =
        revolve ε (deform (W y)) (revolve ε (undo (W x)) p) := by
  obtain ⟨u,hu,hm⟩ := tube_motion hs he hr hy hw ha.self_of_nhds hA
  refine ⟨u,hu,?_,hm⟩
  have ht : 3/2 < s := by linarith
  have hv : ∀ᶠ y in 𝓝 x, (u y).val = A y := by
    filter_upwards [hm,hA] with y hmy hAy
    funext i
    apply sobolevEmbed_injective ht
    apply BoundedContinuousFunction.ext
    intro p
    have hp := tube_relative he hy (W y) p.ofLp
    rw [← hmy,movedPoint,add_sub_cancel_left] at hp
    rw [hAy,← hp]
    exact real_values ht (u y) i p
  filter_upwards [ha,hv.eventually_nhds] with z hz h
  apply smooth_closed_range (realVec ht).subtypeₗᵢ
  exact hz.congr_of_eventuallyEq h

variable {hs : 3/2 < s-1} {x : E} {u : E → Motion hs}

private lemma motion_coord_read (hs : 3/2 < s-1) (v : Motion hs) (i : Fin 3) (p : Domain) :
    sobolevEmbed hs (lower (by linarith : s-1 ≤ s) (v.val i)) p =
      ((canonicalChart hs).u v p.ofLp i : ℂ) := by
  have h : 3/2 < s := by linarith
  obtain ⟨f,hf,he⟩ := sobolevEmbed_represents h (v.val i)
  have hl := sobolevEmbed_ae hs _ f ((lower_spec (by linarith : s-1 ≤ s) (v.val i)).trans hf)
  exact (congrFun (Measure.eq_of_ae_eq (hl.symm.trans he)
    (sobolevEmbed hs _).continuous (sobolevEmbed h _).continuous) p).trans (real_values h v i p)

/-- Cut off the Cartesian identity outside the tube and retain the moving displacement. -/
theorem near_moved_coordinates (hu : LocalMotion hs r x u)
    (hdiff : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z) (hr : 8 ≤ r) :
    ∃ P : E → Space → Space, (∀ᶠ z in 𝓝 x, ∀ i, LocalPatch hs 0 r z (fun y p => P y p i)) ∧
      ∀ᶠ y in 𝓝 x, ∀ p, radial p ≤ 4 → P y p = movedPoint (canonicalChart hs) (u y) p := by
  obtain ⟨χ,hχ,ho⟩ := ball_cut (by norm_num : (0:ℝ) < 4)
  let P := fun y p => χ.val p • p + (canonicalChart hs).u (u y) p
  refine ⟨P,?_,Eventually.of_forall fun y p hp => ?_⟩
  · filter_upwards [hdiff,hu.2.2.eventually_nhds] with z hz hoz
    intro i
    let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    let Q := fun p : Space => χ.val p * p i
    have hd : ContDiff ℝ ∞ Q := χ.smooth.mul (by fun_prop)
    have hc : HasCompactSupport Q := χ.compact.mul_right (f' := fun p => p i)
    obtain ⟨a,ha⟩ := smooth_coord hs (Complex.ofRealCLM.contDiff.comp (hd.comp L.contDiff))
      ((hc.comp_homeomorph L.toHomeomorph).comp_left rfl)
    let D := (lower (by linarith : s-1 ≤ s)).comp
      ((ContinuousLinearMap.proj i).comp (Motion hs).subtypeL)
    have hA : ContDiffAt ℝ ∞ (fun y => a + D (u y)) z :=
      contDiffAt_const.add (D.contDiff.contDiffAt.comp _ hz)
    have hr' : 1 ≤ r := by linarith
    apply LocalPatch.forget_weight (q := 4) _ hr'
    apply compact_patch hr' hA
    filter_upwards [hoz] with y hy
    constructor
    · intro p
      rw [map_add,add_apply,ha]
      change ((Q p.ofLp : ℂ) + sobolevEmbed hs (lower (by linarith : s-1 ≤ s)
        ((u y).val i)) p) = _
      rw [motion_coord_read,← Complex.ofReal_add]
      rfl
    intro p hp
    simp [P,ho p (by linarith),hy p (by linarith)]
  simp [P,hχ p hp,movedPoint]

end Dust.Spectral.Spatial

#print axioms Dust.Spectral.Spatial.near_tube_motion
#print axioms Dust.Spectral.Spatial.near_moved_coordinates
