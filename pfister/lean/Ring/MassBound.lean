import Ring.BandData
open Dust.Finite Set MeasureTheory
noncomputable section
namespace Dust.Spectral

theorem mass_bound {s : Set XY} {w : XY → ℝ} (u : XY → XY) {C : ℝ}
    (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) (hi : IntegrableOn w s) (hb : ∀ p, |w p| ≤ C)
    (hy : Measurable (fun i : s => deform u i)) :
    (bandMass u s w).real (closedRegion 2) ≤ C * volume.real s := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have := label_finite (w := posWeight w) hs (Integrable.pos_part hi)
  unfold bandMass Measure.real
  rw [Measure.map_apply hy (measurableSet_closedRegion 2)]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))) ?_
  unfold labelMass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h : (volume.comap (Subtype.val : s → XY)) univ = volume s := by
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtypeVal hs).measurableSet_image' _ MeasurableSet.univ]
    simp
  have le : (∫⁻ i : s, ENNReal.ofReal (posWeight w i) ∂volume.comap (Subtype.val : s → XY)) ≤
      ENNReal.ofReal C * volume s := by
    rw [← h, ← lintegral_const]
    exact lintegral_mono (fun i => ENNReal.ofReal_le_ofReal
      (max_le ((le_abs_self _).trans (hb i)) hC))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) le

end Dust.Spectral
#print axioms Dust.Spectral.mass_bound
