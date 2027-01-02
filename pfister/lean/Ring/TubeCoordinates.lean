import Ring.TubeMatter

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs}

private lemma displacement_coord (hs : 3/2 < s-1) (v : Motion hs) (i : Fin 3) (p : Domain) :
    sobolevEmbed hs (lower (by linarith : s-1 ≤ s) (v.val i)) p =
      ((canonicalChart hs).u v p.ofLp i : ℂ) := by
  have h : 3/2 < s := by linarith
  obtain ⟨f,hf,he⟩ := sobolevEmbed_represents h (v.val i)
  have hl := sobolevEmbed_ae hs _ f ((lower_spec (by linarith : s-1 ≤ s) (v.val i)).trans hf)
  exact (congrFun (Measure.eq_of_ae_eq (hl.symm.trans he)
    (sobolevEmbed hs _).continuous (sobolevEmbed h _).continuous) p).trans (real_values h v i p)

/-- Cut off the Cartesian identity outside the tube and retain the moving displacement. -/
theorem moved_coordinates (hu : LocalMotion hs r x u) (hr : 8 ≤ r) :
    ∃ P : E → Space → Space, (∀ i, LocalPatch hs 0 r x (fun y p => P y p i)) ∧
      ∀ᶠ y in 𝓝 x, ∀ p, radial p ≤ 4 → P y p = movedPoint (canonicalChart hs) (u y) p := by
  obtain ⟨χ,hχ,ho⟩ := ball_cut (by norm_num : (0:ℝ) < 4)
  let P := fun y p => χ.val p • p + (canonicalChart hs).u (u y) p
  refine ⟨P,?_,Eventually.of_forall fun y p hp => ?_⟩
  · intro i
    let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    let Q := fun p : Space => χ.val p * p i
    have hd : ContDiff ℝ ∞ Q := χ.smooth.mul (by fun_prop)
    have hc : HasCompactSupport Q := χ.compact.mul_right (f' := fun p => p i)
    obtain ⟨a,ha⟩ := smooth_coord hs (Complex.ofRealCLM.contDiff.comp (hd.comp L.contDiff))
      ((hc.comp_homeomorph L.toHomeomorph).comp_left rfl)
    let D := (lower (by linarith : s-1 ≤ s)).comp
      ((ContinuousLinearMap.proj i).comp (Motion hs).subtypeL)
    have hA : ContDiffAt ℝ ∞ (fun y => a + D (u y)) x :=
      contDiffAt_const.add (D.contDiff.contDiffAt.comp _ hu.1)
    have hr' : 1 ≤ r := by linarith
    apply LocalPatch.forget_weight (q := 4) _ hr'
    apply compact_patch hr' hA
    filter_upwards [hu.2.2] with y hy
    constructor
    · intro p
      rw [map_add,add_apply,ha]
      change ((Q p.ofLp : ℂ) + sobolevEmbed hs (lower (by linarith : s-1 ≤ s)
        ((u y).val i)) p) = _
      rw [displacement_coord,← Complex.ofReal_add]
      rfl
    intro p hp
    simp [P,ho p (by linarith),hy p (by linarith)]
  simp [P,hχ p hp,movedPoint]

end Dust.Spectral.Spatial
