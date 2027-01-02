import Ring.FluxWeakThree
import Ring.PoissonByParts
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

open scoped ContDiff
open Real
variable {B : Dust.Metric}

def spaceLap (u : Space → ℝ) (x : Space) :=
  ∑ k : Fin 3, partialD k.succ (partialD k.succ u) x

lemma spaceLap_cont {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) : Continuous (spaceLap u) := by
  unfold spaceLap
  exact continuous_finsetSum _ fun k _ => test_partial_cont (smooth_stationary_partial hu k.succ) k

theorem poisson_recover (hc : 0 ≤ C) (hb : DecaySource C B) (i j : Index)
    (hu : ContDiff ℝ ∞ (fun x => poissonMetric B x i j)) (x : Space) :
    spaceLap (fun y => poissonMetric B y i j) x = B x i j := by
  let u := fun x => poissonMetric B x i j
  let f := fun x => B x i j
  obtain ⟨hm,hw⟩ := hb i j
  have hz : ∀ z, spaceLap u z - f z = 0 := by
    apply poisson_test_zero ((spaceLap_cont hu).sub hm)
    intro φ hd hs
    have h₁ : Integrable (fun z => spaceLap u z * φ z) :=
      ((spaceLap_cont hu).mul hd.continuous).integrable_of_hasCompactSupport hs.mul_left
    have h₂ : Integrable (fun z => f z * φ z) :=
      (hm.mul hd.continuous).integrable_of_hasCompactSupport hs.mul_left
    have hi (k : Fin 3) : Integrable (fun z => partialD k.succ (partialD k.succ u) z * φ z) :=
      ((test_partial_cont (smooth_stationary_partial hu k.succ) k).mul
        hd.continuous).integrable_of_hasCompactSupport hs.mul_left
    have he (k : Fin 3) :
        (∫ z, partialD k.succ (partialD k.succ u) z * φ z) =
        -(∫ z, (∫ y, fluxKernel k (z-y) * f y) * partialD k.succ φ z) / (4*π) := by
      rw [poisson_by_parts hu hd hs k]
      simp_rw [poisson_partial hc hb i j (hu.differentiable (by simp)) k,div_mul_eq_mul_div]
      rw [integral_div,neg_div]
    change (∫ z, (spaceLap u z - f z) * φ z) = 0
    simp only [sub_mul]
    rw [integral_sub h₁ h₂,sub_eq_zero]
    simp only [spaceLap,Finset.sum_mul]
    rw [integral_finsetSum _ (fun k _ => hi k)]
    simp_rw [he]
    rw [← Finset.sum_div,Finset.sum_neg_distrib,flux_weak_three hc hm hw hd hs]
    field_simp
    rfl
  exact sub_eq_zero.mp (hz x)

end Dust.Spectral
