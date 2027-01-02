import Ring.FreeLaw
import Ring.SourcePreservation

noncomputable section
open Dust.Finite Dust.RelMotion
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

private theorem free_pair_lower (g : Tensor) (v u : Dust.Vec) :
    pairing g v u = ∑ i, Dust.lower g u i * v i := by
  unfold pairing Dust.lower
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Express the source through invariant scalar pairings before rotating. -/
private theorem free_pair_matter (g : Tensor) (u : Dust.Vec) (ρ : ℝ) (v w : Dust.Vec) :
    pairing (Matrix.of (matterRhs g u ρ)) v w =
      -16 * Real.pi * ρ * (pairing g v u * pairing g w u + pairing g v w / 2) := by
  rw [free_pair_lower g v u,free_pair_lower g w u]
  unfold pairing
  rw [Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply,matterRhs]
  ring

private theorem masked_velocity_spin (R : ℝ) (v : Dust.Vec) (θ : ℝ) (x : Space) :
    maskedVelocity 1 R v (spin θ x) = liftSpin θ (maskedVelocity 1 R v x) := by
  ext i
  fin_cases i <;> simp [maskedVelocity,liftSpin,spin,spacePart,rotation,Dust.xy] <;> ring

theorem independent_symmetry {U : Metric} (h : SourceSymmetry U)
    (δ ε t : ℝ) (W V : XY → XY) (wgt : XY → ℝ) :
    SourceSymmetry (independentMatter δ ε t W V wgt U) := by
  constructor
  · intro x i j
    have hg : trialMetric δ U x i j = trialMetric δ U x j i := by
      change RelMotion.flat i j + δ^2 * U x i j = RelMotion.flat j i + δ^2 * U x j i
      rw [h.1 x i j]
      by_cases hi : i = j
      · rw [hi]
      simp [RelMotion.flat,hi,Ne.symm hi]
    simp only [independentMatter,Matrix.of_apply,matterRhs,hg]
    ring
  intro θ x v w
  simp only [independentMatter,sectionAt_spin,free_pair_matter,masked_velocity_spin,
    trial_axial h.2 δ θ x]

theorem free_source_symmetry {U : Metric} (h : SourceSymmetry U)
    (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j))
    (δ ε t : ℝ) (W : XY → XY) {b : ℝ} {bb : 1 < b-1} (q : FreeArgs bb) :
    SourceSymmetry (freeSource bb δ ε t W q U) := by
  have hm : SourceSymmetry (spatialMatterRhs δ ε t W U) :=
    ⟨spatialMatterRhs_symmetric δ ε t W h.1,spatialMatterRhs_axial δ ε t W h.2⟩
  have hn := independent_symmetry h δ ε t W (freeVelocity bb q) (freeWeight bb q)
  convert hn.add ((einstein_symmetry h hu δ ε t W).add (hm.smul (-1))) using 1
  funext x
  apply Matrix.ext
  intro i j
  simp only [freeSource,Matrix.of_apply,zoomRhs,Pi.add_apply,Pi.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,einsteinSource,candidate]
  ring

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.free_source_symmetry
