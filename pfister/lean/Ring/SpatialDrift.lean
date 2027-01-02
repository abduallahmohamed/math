import Ring.SpatialTransfer
import Ring.SpatialWeak
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

abbrev Mat := Fin 3 → Vec
abbrev Row := Mat →L[ℝ] Vec →L[ℝ] Coeff

def packRows {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Fin 3 → Mat →L[ℝ] Vec →L[ℝ] F) : Mat →L[ℝ] Vec →L[ℝ] (Fin 3 → F) := by
  let T : Mat →ₗ[ℝ] Vec →L[ℝ] (Fin 3 → F) :=
    { toFun := fun m => ContinuousLinearMap.pi fun i => A i m
      map_add' := by intro m l; ext x i; simp
      map_smul' := by intro c m; ext x i; simp }
  exact T.mkContinuous ‖A‖ fun m => ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun x => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      ((A i).le_opNorm₂ m x).trans (by
        gcongr
        exact norm_le_pi_norm A i)

def assemble (R : Fin 3 → Fin 3 → Row) : Mat →L[ℝ] Drift :=
  (ContinuousLinearMap.prodₗᵢ ℝ :
    ((Vec →L[ℝ] Coeff) × (Vec →L[ℝ] Mat)) ≃ₗᵢ[ℝ] Drift).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((∑ i, R i i).prod (packRows fun i => packRows fun j => R j i - R i j))

def entry (i j : Fin 3) : Mat →L[ℝ] Coeff :=
  (ContinuousLinearMap.proj j : Vec →L[ℝ] Coeff).comp (.proj i)

variable {s : ℝ}

def strongRow (hs : 3/2 < s-1) (i k : Fin 3) : Row :=
  ∑ j : Fin 3, ((ContinuousLinearMap.compL ℝ Vec Coeff Coeff).flip
    ((diff s j).comp (.proj k))).comp ((strongMul hs).comp (entry i j))

def weakRow (hs : 3/2 < s-1) (i k : Fin 3) : Row :=
  ∑ j : Fin 3, ((ContinuousLinearMap.compL ℝ Vec Coeff Coeff) (diff 0 j)).comp
    (((ContinuousLinearMap.compL ℝ Vec Coeff Coeff).flip (.proj k)).comp
      ((weakProduct hs).comp (entry i j)))

end Dust.Spectral.Spatial
