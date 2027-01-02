import Ring.DiskRestriction
import Ring.TrimChart

noncomputable section
open Dust.Finite MeasureTheory
namespace Dust.Spectral
variable {r : ℝ}
set_option maxHeartbeats 1800000

theorem Represents.continuous {hr : 1 < r} {w : XY → ℝ} {a : Coeff}
    (ha : Represents hr a w) : Continuous w := by
  have e : w = fun p => (sobolevEmbed hr a (xy.symm p)).re := by
    funext p
    simp [ha (xy.symm p)]
  rw [e]
  exact Complex.continuous_re.comp ((sobolevEmbed hr a).continuous.comp xy.symm.continuous)

/-- A common neighborhood for both actual forces, with no band or chart estimates
as hypotheses. The shape and the weight are given by plane Sobolev extensions. -/
theorem disk_force {r : ℝ} (hr : 1 < r-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u : XY → XY} {x : Pair} {w : XY → ℝ}
      {a : Coeff} {ε : ℝ}, ShapeRep hr u x → ‖x‖ < δ →
      Represents hr a w → Function.support w ⊆ closedRegion (3/2) →
      0 < ε → ε < δ →
      let E := signedField u (closedRegion (3/2)) w
      let h : 1 < r := by linarith
      DiskRegular h (E (radialPart ε 1 0) ∘ deform u) (E (radialPart ε 0 1) ∘ deform u) ∧
      DiskRegular h (E (fun _ => flatX) ∘ deform u) (E (fun _ => flatZ) ∘ deform u) := by
  obtain ⟨d,hd,hD⟩ := force_neighborhood hr
  obtain ⟨η,hη,hT⟩ := trim_small hr hd
  refine ⟨min η (min d (1/24)),by positivity,?_⟩
  intro u x w a ε hx hs hw hw' he he'
  let s := closedRegion (3/2)
  have hm : MeasurableSet s := measurableSet_closedRegion _
  have hi : IntegrableOn w s := hw.continuous.continuousOn.integrableOn_compact
    (compact_closedRegion _)
  have hw'' : Represents hr a (s.indicator w) := by
    rw [Set.indicator_eq_self.mpr hw']
    exact hw
  obtain ⟨hx',hK,k,hk,h⟩ := hT hx (lt_min_iff.mp hs).1 (Set.Subset.rfl : s ⊆ closedRegion (3/2))
  obtain ⟨M,hM⟩ := (compact_closedRegion (3/2)).exists_bound_of_continuousOn
    hw.continuous.continuousOn
  obtain ⟨hed,hee⟩ := lt_min_iff.mp (lt_min_iff.mp he').2
  obtain ⟨hR,hL⟩ := hD h hk (trim_rep hx) hx' hm hw.continuous.measurable hi
    (le_max_right M 0) (fun p hp => (hM p hp).trans (le_max_left _ _)) he hed ⟨a,hw''⟩
  obtain ⟨bR,bL⟩ := actual_band hr h.toSmallChange hm hi hK he hee.le
  have hr' : 1 < r := by linarith
  exact ⟨disk_restrict hr' Set.Subset.rfl (hR bR),disk_restrict hr' Set.Subset.rfl (hL bL)⟩

end Dust.Spectral
