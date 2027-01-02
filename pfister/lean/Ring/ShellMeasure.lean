import Ring.SpatialAlgebra

open MeasureTheory
namespace Dust.Spectral.Spatial

/-- Positive spatial rescaling preserves membership in every Lᵖ. -/
theorem shell_memLp (c : ℝ) (hc : 0 < c) {p : ENNReal} {a : Domain → ℂ}
    (ha : MemLp a p volume) : MemLp (fun x : Domain => a (c • x)) p volume := by
  have hm : MemLp a p (Measure.map (fun x : Domain => c • x) volume) := by
    rw [Measure.map_addHaar_smul volume hc.ne']
    exact ha.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (show Continuous (fun x : Domain => c • x) by fun_prop).aemeasurable

end Dust.Spectral.Spatial
