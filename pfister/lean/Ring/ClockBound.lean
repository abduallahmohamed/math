import Ring.CandidateStar
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

lemma metric_upper {g : Tensor} (hg : ∀ i j, |g i j - Dust.flat i j| ≤ 1/8) (v : Vec) :
    pairing g v v - pairing Dust.flat v v ≤ (∑ i : Index, v i ^ 2) / 2 := by
  let G : Tensor := fun i j => 2 * Dust.flat i j - g i j
  have hm (i j : Index) : |G i j - Dust.flat i j| ≤ 1/8 := by
    rw [show G i j - Dust.flat i j = -(g i j - Dust.flat i j) by unfold G; ring,abs_neg]
    exact hg i j
  have he : pairing G v v = 2 * pairing Dust.flat v v - pairing g v v := by
    simp only [G,pairing,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  linarith [pairing_lower hm v]

theorem clock_of_bound {R : ℝ} {A : Tensor} {v : XY}
    (hg : ∀ i j, |perturbed δ A i j - Dust.flat i j| ≤ 1/8)
    (hr : 0 < R) (hv : (δ*v.1)^2 + (δ*v.2)^2 ≤ 1/4) :
    ClockRegion δ R v A := by
  have hu := metric_upper hg (RelMotion.meridian δ v)
  have hl := pairing_lower hg (phiVec R)
  have ht : pairing Dust.flat (RelMotion.meridian δ v) (RelMotion.meridian δ v) =
      -1 + (δ*v.1)^2 + (δ*v.2)^2 := by
    simp [Dust.flat,pairing,RelMotion.meridian,RelMotion.velocity,Index,Fin.sum_univ_four]
    ring
  have hp : pairing Dust.flat (phiVec R) (phiVec R) = R^2 := by
    simp [Dust.flat,pairing,phiVec,Index,Fin.sum_univ_four,sq]
  rw [ht] at hu
  rw [hp] at hl
  change pairing _ (RelMotion.meridian δ v) _ - _ ≤
    (∑ i : Fin 4, RelMotion.meridian δ v i ^ 2) / 2 at hu
  rw [Fin.sum_univ_four] at hu
  rw [Fin.sum_univ_four] at hl
  change pairing _ _ _ - _ ≤ (1^2 + (δ*v.1)^2 + (δ*0*0)^2 + (δ*v.2)^2)/2 at hu
  change -(0^2+0^2+R^2+0^2)/2 ≤ _ at hl
  constructor
  · unfold coeffA
    linarith
  · unfold coeffC
    linarith [sq_pos_of_pos hr]
end Dust.Spectral
