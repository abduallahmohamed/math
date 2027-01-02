import Ring.Stress

/-! Recover the stationary Cartesian Einstein equation after gauge elimination. -/
noncomputable section
namespace Dust.Fields

variable (F : Fields)

/-- Components of the contracted connection in the fixed Cartesian chart. -/
def contracted (a : Index) (x : Space) : ℝ :=
  ∑ i, ∑ j, F.gi x i j * F.Γ a i j x

def gaugeCovector (j : Index) (x : Space) : ℝ :=
  lower (F.g x) (fun a => F.contracted a x) j

/-- Lower the gauge index before taking its covariant derivative. -/
def gaugeDerivative (i j : Index) (x : Space) : ℝ :=
  partialD i (F.gaugeCovector j) x - ∑ k, F.Γ k i j x * F.gaugeCovector k x

def reducedRic (i j : Index) (x : Space) : ℝ :=
  F.ric i j x - (F.gaugeDerivative i j x + F.gaugeDerivative j i x) / 2

lemma gaugeCovector_zero (hz : F.contracted = 0) (j : Index) :
    F.gaugeCovector j = 0 := by
  funext x
  simp [gaugeCovector, lower, hz]

lemma reducedRic_eq_ric (hz : F.contracted = 0) (i j : Index) (x : Space) :
    F.reducedRic i j x = F.ric i j x := by
  simp [reducedRic, gaugeDerivative, F.gaugeCovector_zero hz, partialD]

/-- No assumption of the full field equations. Vanishing of the entire gauge
field, including the vacuum, removes the differentiated correction. -/
theorem einstein_of_reduced (hz : F.contracted = 0)
    (hr : ∀ x i j, F.reducedRic i j x = 8 * Real.pi * F.traceReverse F.stress i j x)
    (hn : ∀ x, 0 ≤ F.rho x)
    (hu : ∀ x ∈ F.support, pairing (F.g x) (F.u x) (F.u x) = -1)
    (x : Space) (i j : Index) :
    F.ric i j x = 8 * Real.pi * F.rho x *
      (lower (F.g x) (F.u x) i * lower (F.g x) (F.u x) j + F.g x i j / 2) := by
  rw [← F.reducedRic_eq_ric hz i j x, hr, F.trace_reverse_stress i j x (hn x) (hu x)]

end Dust.Fields
