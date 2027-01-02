import Ring.TraceCylinder
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

abbrev TraceCut := Cut {p : Space | 0 < cylR p ∧ radial p < 4}

def TraceBound (s t : ℝ) (χ : TraceCut) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Coeff) (f : Space → ℝ), LocalRep s x f →
    ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ y : Coeff, LocalRep t y (χ.val * (f ∘ meridianPoint)) ∧ ‖y‖ ≤ C * ‖x‖

theorem rep_energy {x : Coeff} {f : Space → ℝ} (hx : LocalRep 0 x f) :
    ‖x‖^2 = ∫ p, (f p)^2 := by
  obtain ⟨a,ha,h⟩ := hx
  rw [represent_injective _ ha,← real_inner_self_eq_norm_sq,L2.inner_def,
    ← spaceTest_integral (fun p => (f p)^2)]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [real_inner_self_eq_norm_sq,hp,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem compact_coeff {f : Space → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ x, LocalRep 0 x f := by
  have hm : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hc
  refine ⟨toCoeff (hm.toLp _),rep_zero ((toCoeff_ae _).trans ?_)⟩
  have hh := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae hm.coeFn_toLp
  filter_upwards [hh] with p hp
  exact congrArg Complex.ofReal hp

end Dust.Spectral.Spatial
