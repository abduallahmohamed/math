import Ring.ScaledPrincipal
import Ring.SpatialMatterRhs
import Ring.LimitMotion
noncomputable section
open Dust.Finite Dust.Clock Real Set Filter Topology
namespace Dust.Spectral
set_option maxHeartbeats 1200000
variable {δ ε t C : ℝ} {W : XY → XY} {U B : Metric}

def einsteinSource (δ ε t : ℝ) (W : XY → XY) (U : Metric) : Metric :=
  fun x i j =>
    let I := (candidate δ ε t W U).gi x
    spatialMatterRhs δ ε t W U x i j +
      (metricTraceD2 U Dust.flat i j x - metricTraceD2 U I i j x) +
      2 * δ^2 * quadRic U I i j x

theorem einsteinSource_zero (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (t : ℝ) (U : Metric) : einsteinSource 0 ε t W U = sourceLimit ε W := by
  funext x
  have hi : (candidate 0 ε t W U).gi x = Dust.flat := by
    change (RelMotion.perturbed 0 (U x))⁻¹ = _
    rw [RelMotion.perturbed_zero,flat_inverse]
    exact Matrix.ext RelMotion.flat_eq
  apply Matrix.ext
  intro i j
  simp [einsteinSource,hi,spatialMatterRhs_zero he hw]

theorem TrialData.residual_eq (d : TrialData δ ε t W U) (x : Space) (i j : Index) :
    let f := candidate δ ε t W U
    δ^2 * (spaceLap (fun y => U y i j) x - einsteinSource δ ε t W U x i j) =
      -2 * (f.reducedRic i j x - 8 * π * f.traceReverse f.stress i j x) := by
  dsimp only [einsteinSource]
  rw [d.reduced_scaled,traceD2_flat]
  linear_combination -d.spatial_rhs x i j

theorem TrialData.reduced_iff_lap (d : TrialData δ ε t W U) :
    ReducedLaw (candidate δ ε t W U) ↔
      ∀ x i j, spaceLap (fun y => U y i j) x = einsteinSource δ ε t W U x i j := by
  unfold ReducedLaw
  refine forall_congr' fun x => forall_congr' fun i => forall_congr' fun j => ?_
  have h := d.residual_eq x i j
  dsimp only at h
  have hn : δ^2 ≠ 0 := pow_ne_zero _ d.strength.ne'
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)
  intro e
  rw [e,sub_self,mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))

def SourceLaw (δ ε t : ℝ) (W : XY → XY) (B : Metric) :=
  B = einsteinSource δ ε t W (poissonMetric B)

theorem TrialData.reduced_iff_source (d : TrialData δ ε t W (poissonMetric B))
    (hc : 0 ≤ C) (hb : DecaySource C B) :
    ReducedLaw (candidate δ ε t W (poissonMetric B)) ↔ SourceLaw δ ε t W B := by
  rw [d.reduced_iff_lap]
  simp only [poisson_recover hc hb _ _ (d.smooth _ _)]
  exact ⟨fun h => funext fun x => Matrix.ext (h x), fun h x i j =>
    congrArg (fun A : Metric => A x i j) h⟩

end Dust.Spectral
