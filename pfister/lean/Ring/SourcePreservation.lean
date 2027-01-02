import Ring.SpinQuad
import Ring.SpinPrincipal
import Ring.MatterSymmetry
import Ring.QuadSymmetry
import Ring.MovingSymmetry
import Ring.PoissonControl
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Matrix

theorem candidate_inverse_symm {U : Metric} (h : ∀ x i j, U x i j = U x j i)
    (δ ε t : ℝ) (W : XY → XY) (x : Space) (i j : Index) :
    (candidate δ ε t W U).gi x i j = (candidate δ ε t W U).gi x j i := by
  have ht : (trialMetric δ U x)ᵀ = trialMetric δ U x := by
    ext a b
    simp only [Matrix.transpose_apply,trialMetric,RelMotion.perturbed,h x b a]
    by_cases h' : a = b
    · subst b; rfl
    simp [RelMotion.flat_eq,Dust.flat,h',Ne.symm h']
  have hi : ((trialMetric δ U x)⁻¹)ᵀ = (trialMetric δ U x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,ht]
  exact congrArg (fun T : Tensor => T j i) hi

theorem einstein_symmetry {U : Metric} (h : SourceSymmetry U)
    (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j))
    (δ ε t : ℝ) (W : XY → XY) : SourceSymmetry (einsteinSource δ ε t W U) := by
  let I := (candidate δ ε t W U).gi
  have hm : SourceSymmetry (spatialMatterRhs δ ε t W U) :=
    ⟨spatialMatterRhs_symmetric δ ε t W h.1,spatialMatterRhs_axial δ ε t W h.2⟩
  have hf : AxialMetric (fun _ => Dust.flat) := by
    intro θ x v w
    simpa only [show RelMotion.flat = Dust.flat from Matrix.ext RelMotion.flat_eq]
      using spin_flat θ v w
  have hi : AxialMetric I := candidate_gi_axial h.2 δ ε t W
  have hT (A : Metric) (ha : AxialMetric A) :
      SourceSymmetry (fun x b c => metricTraceD2 U (A x) b c x) :=
    ⟨fun x i j => metricTraceD2_symm h.1 _ i j x,metricTraceD2_axial h.2 hu ha⟩
  have hQ : SourceSymmetry (fun x b c => quadRic U (I x) b c x) :=
    ⟨fun x i j => quadRic_symm h.1 (candidate_inverse_symm h.1 δ ε t W x) i j x,
      quadRic_axial h.2 hu hi⟩
  have H := (hm.add ((hT _ hf).add ((hT _ hi).smul (-1)))).add (hQ.smul (2*δ^2))
  convert H using 1
  funext x
  apply Matrix.ext
  intro i j
  change spatialMatterRhs δ ε t W U x i j +
    (metricTraceD2 U Dust.flat i j x - metricTraceD2 U (I x) i j x) +
    2 * δ^2 * quadRic U (I x) i j x =
    spatialMatterRhs δ ε t W U x i j +
    (metricTraceD2 U Dust.flat i j x + (-1:ℝ) * metricTraceD2 U (I x) i j x) +
    2 * δ^2 * quadRic U (I x) i j x
  ring

end Dust.Spectral.Spatial
