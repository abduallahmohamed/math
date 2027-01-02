import Ring.SpatialMatterRhs
import Ring.TrialBounds

noncomputable section
open Dust.Finite Dust.RelMotion
namespace Dust.Spectral

private theorem pair_lower (g : Tensor) (v u : Vec) :
    pairing g v u = ∑ i, lower g u i * v i := by
  unfold pairing lower
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Express the source through invariant scalar pairings before rotating. -/
private theorem pair_matter (g : Tensor) (u : Vec) (ρ : ℝ) (v w : Vec) :
    pairing (fun i j => matterRhs g u ρ i j) v w =
      -16 * Real.pi * ρ * (pairing g v u * pairing g w u + pairing g v w / 2) := by
  rw [pair_lower g v u,pair_lower g w u]
  unfold pairing
  rw [Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold matterRhs
  ring

theorem spatialMatterRhs_symmetric (δ ε t : ℝ) (W : XY → XY) {U : Metric}
    (hs : ∀ x i j, U x i j = U x j i) :
    ∀ x i j, spatialMatterRhs δ ε t W U x i j = spatialMatterRhs δ ε t W U x j i := by
  intro x i j
  have hg : (candidate δ ε t W U).g x i j = (candidate δ ε t W U).g x j i := by
    change RelMotion.flat i j + δ^2 * U x i j = RelMotion.flat j i + δ^2 * U x j i
    rw [hs x i j]
    by_cases h : i = j
    · rw [h]
    simp [RelMotion.flat,h,Ne.symm h]
  simp only [spatialMatterRhs,matterRhs,hg]
  ring

theorem spatialMatterRhs_axial (δ ε t : ℝ) (W : XY → XY) {U : Metric} (ha : AxialMetric U) :
    AxialMetric (spatialMatterRhs δ ε t W U) := by
  intro θ x v w
  have hd : spatialScaledDensity δ ε t W U (spin θ x) = spatialScaledDensity δ ε t W U x := by
    simp only [spatialScaledDensity,spatialDensity,revolve_spin,sectionAt_spin]
  simp only [spatialMatterRhs,candidate,pair_matter,hd,extendVelocity_spin,
    trial_axial ha δ θ x]

end Dust.Spectral
