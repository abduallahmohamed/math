import Ring.ChartReplace

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set
namespace Dust.Spectral.Spatial
variable {ε : ℝ} {W : XY → XY}
set_option maxHeartbeats 800000

theorem finite_radius (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W) {a : XY}
    (ha : rad a ≤ 3) : 0 < radiusAt ε W a := by
  apply scaled_positive he
  exact inside_of_fixed hw.1.1 (fun p h => by simp [deform,hw.2 p h]) ha

theorem finite_sourceLimit_eq (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W)
    (L : ℝ) (V : XY → XY) (H : XY → Tensor) (x : Space) (i j : Index) :
    let a := sectionAt ε (revolve ε (undo W) x)
    sourceLimit ε W x i j =
      scaledMatter 0 (radiusAt ε W a) L ε (areaAt W a) (density a) (V a) (H a) i j := by
  intro a
  change (if i = j then -8 * π * limitLabel ε W a else 0) = _
  by_cases h : rad a < 1
  · have hr : 0 < radiusAt ε W a := finite_radius he hw (by linarith)
    rw [matter_zero hr]
    have hl (k : Index) : Dust.lower RelMotion.flat (basis 0) k = if k = 0 then -1 else 0 := by
      fin_cases k <;> simp [Dust.lower,flat_eq,Dust.flat,basis,Pi.single_apply]
    rw [matterRhs,hl,hl,flat_eq]
    unfold limitLabel
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [Dust.flat]
        ring
      simp [Dust.flat,Ne.symm hj,hj]
    by_cases hij : i = j
    · subst j
      simp [Dust.flat,hi]
      ring
    simp [Dust.flat,hi,hij]
  have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ (le_of_not_gt h)
  simp [scaledMatter,matterRhs,scaledDensity,limitLabel,hz]

theorem finite_matter_zero (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W)
    (t : ℝ) (U : Metric) : spatialMatterRhs 0 ε t W U = sourceLimit ε W := by
  funext x
  apply Matrix.ext
  intro i j
  let a := sectionAt ε (revolve ε (undo W) x)
  let H := onRing ε W U
  have heq := finite_sourceLimit_eq he hw (√(t/ε)) (sectionVelocity W) H x i j
  refine Eq.trans ?_ heq.symm
  let ρ := spatialScaledDensity 0 ε t W U x
  change matterRhs (perturbed 0 (U x)) ((candidate 0 ε t W U).u x) ρ i j =
    matterRhs (perturbed 0 (H a)) (ringVelocity 0 ε t W U a) ρ i j
  rw [perturbed_zero, perturbed_zero]
  by_cases ha : rad a < 1
  · have hr : 0 < radiusAt ε W a := finite_radius he hw (by linarith)
    have hv : ringVelocity 0 ε t W U a = basis 0 :=
      (clock_initial hr (√(t/ε)) (sectionVelocity W a) (H a)).2.2.2
    have hu : (candidate 0 ε t W U).u x = basis 0 := by
      change extendVelocity ε W (ringVelocity 0 ε t W U) x = _
      have hl : undo W (sectionAt ε x) = a := chart_section he hw x
      ext k
      fin_cases k <;>
        simp [extendVelocity, cutLabel, hl, velocityCut_one ha.le, hv, basis]
    rw [hu, hv]
  have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ (le_of_not_gt ha)
  have hρ : ρ = 0 := by
    change density a / _ = 0
    rw [hz, zero_div]
  simp [matterRhs, hρ]

theorem finite_source_zero (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W)
    (t : ℝ) (U : Metric) : einsteinSource 0 ε t W U = sourceLimit ε W := by
  funext x
  have hi : (candidate 0 ε t W U).gi x = Dust.flat := by
    change (RelMotion.perturbed 0 (U x))⁻¹ = _
    rw [RelMotion.perturbed_zero,flat_inverse]
    exact Matrix.ext RelMotion.flat_eq
  apply Matrix.ext
  intro i j
  simp [einsteinSource,hi,finite_matter_zero he hw]

end Dust.Spectral.Spatial
