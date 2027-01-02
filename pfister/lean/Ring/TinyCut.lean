import Ring.SpatialCutL2
import Mathlib.Topology.UrysohnsLemma

open MeasureTheory Filter Topology Set
namespace Dust.Spectral.Spatial

/-- A compact cutoff equal to one near the origin with arbitrarily small squared integral. -/
theorem tiny_cut {η : ℝ} (hη : 0 < η) :
    ∃ χ : Space → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
      (∀ᶠ p in 𝓝 (0 : Space), χ p = 1) ∧ (∫ p, (χ p)^2) < η := by
  have h0 : volume ({0} : Set Space) < ENNReal.ofReal η := by
    rw [measure_singleton]
    exact ENNReal.ofReal_pos.mpr hη
  obtain ⟨U,h0U,ho,hm⟩ := Set.exists_isOpen_lt_of_lt _ _ h0
  obtain ⟨K,hK,h0K,hKU⟩ := exists_compact_subset ho (h0U (mem_singleton (0 : Space)))
  obtain ⟨χ,hχ,hz,hc,hb⟩ := exists_continuous_one_zero_of_isCompact hK ho.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKU)
  refine ⟨χ,χ.continuous,hc,?_,?_⟩
  · filter_upwards [mem_interior_iff_mem_nhds.mp h0K] with p hp
    exact hχ hp
  · have hfin : volume U ≠ ⊤ := (hm.trans_le le_top).ne
    have hi : Integrable (U.indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const hfin).integrable_indicator ho.measurableSet
    refine lt_of_le_of_lt (integral_mono_of_nonneg
      (Eventually.of_forall (fun p => sq_nonneg (χ p))) hi ?_) ?_
    · apply Eventually.of_forall
      intro p
      by_cases hp : p ∈ U
      · rw [indicator_of_mem hp]
        exact pow_le_one₀ (hb p).1 (hb p).2
      · have he : χ p = 0 := hz hp
        simp [indicator_of_notMem hp,he]
    · rw [integral_indicator ho.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
      simpa [Measure.real, ENNReal.toReal_ofReal hη.le] using
        (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hm

end Dust.Spectral.Spatial
