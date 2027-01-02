import Ring.CandidateStar

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set
namespace Dust.Spectral
variable {δ ε t : ℝ} {W : XY → XY} {U : Metric}

/-- The density coefficient before multiplying by the squared strength.
The metric and clock in the mass factor are evaluated on the meridian. -/
def spatialScaledDensity (δ ε t : ℝ) (W : XY → XY) (U : Metric) : Space → ℝ :=
  spatialDensity ε (revolve ε (undo W)) fun a =>
    let R := radiusAt ε W a
    let H := onRing ε W U a
    scaledDensity (perturbed δ H) (gammaAt δ R (√(t/ε)) (sectionVelocity W a) H)
      R ε (areaAt W a) (density a)

def spatialMatterRhs (δ ε t : ℝ) (W : XY → XY) (U : Metric) : Metric :=
  let F := candidate δ ε t W U
  fun x i j => matterRhs (F.g x) (F.u x) (spatialScaledDensity δ ε t W U x) i j

/-- The mass and velocity charts assign the same label, including on the axis. -/
lemma undo_section (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W) (x : Space) :
    undo W (sectionAt ε x) = sectionAt ε (revolve ε (undo W) x) := by
  have ho (p : XY) (h : 3 < rad p) : undo W p = p := by
    have hp : deform W p = p := by simp [deform,hw.outside p h]
    simpa only [hp] using hw.small.left p
  by_cases h : 3 < rad (sectionAt ε x)
  · rw [revolve_fixed he.1 (ho _ h), ho _ h]
  have hx := scaled_positive he (le_of_not_gt h)
  have hp := scaled_positive he (inside_of_fixed hw.small.right.injective ho (le_of_not_gt h))
  obtain ⟨θ,hθ⟩ := section_cylinder he.1 x
  symm
  exact (congrArg (sectionAt ε ∘ revolve ε (undo W)) hθ.symm).trans (by
    rw [Function.comp_apply, revolve_cylinder he.1 _ _ hx, sectionAt_cylinder he.1 _ hp])

theorem spatialMatterRhs_zero (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (t : ℝ) (U : Metric) : spatialMatterRhs 0 ε t W U = sourceLimit ε W := by
  funext x
  apply Matrix.ext
  intro i j
  let a := sectionAt ε (revolve ε (undo W) x)
  let H := onRing ε W U
  have heq := sourceLimit_eq he hw (√(t/ε)) (sectionVelocity W) H x i j
  refine Eq.trans ?_ heq.symm
  let ρ := spatialScaledDensity 0 ε t W U x
  change matterRhs (perturbed 0 (U x)) ((candidate 0 ε t W U).u x) ρ i j =
    matterRhs (perturbed 0 (H a)) (ringVelocity 0 ε t W U a) ρ i j
  rw [perturbed_zero, perturbed_zero]
  by_cases ha : rad a < 1
  · have hr : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
    have hv : ringVelocity 0 ε t W U a = basis 0 :=
      (clock_initial hr (√(t/ε)) (sectionVelocity W a) (H a)).2.2.2
    have hu : (candidate 0 ε t W U).u x = basis 0 := by
      change extendVelocity ε W (ringVelocity 0 ε t W U) x = _
      have hl : undo W (sectionAt ε x) = a := undo_section he hw x
      ext k
      fin_cases k <;>
        simp [extendVelocity, cutLabel, hl, velocityCut_one ha.le, hv, basis]
    rw [hu, hv]
  have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ (le_of_not_gt ha)
  have hρ : ρ = 0 := by
    change density a / _ = 0
    rw [hz, zero_div]
  simp [matterRhs, hρ]

theorem TrialData.spatial_rhs (d : TrialData δ ε t W U) (x : Space) (i j : Index) :
    let F := candidate δ ε t W U
    δ^2 * spatialMatterRhs δ ε t W U x i j = -2 * (8 * π * F.traceReverse F.stress i j x) := by
  intro F
  have hρ : F.rho x = δ^2 * spatialScaledDensity δ ε t W U x := rfl
  rw [F.trace_reverse_stress i j x (d.matching.spatial.sign x)
    (fun hx => (d.matching.clocks d.symmetries x hx).2), hρ]
  change δ^2 * matterRhs (F.g x) (F.u x) (spatialScaledDensity δ ε t W U x) i j = _
  unfold matterRhs
  ring

end Dust.Spectral
