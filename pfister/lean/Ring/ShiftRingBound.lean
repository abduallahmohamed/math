import Ring.NewtonBranch

open Dust.Finite Dust.Clock Real Set
noncomputable section
namespace Dust.Spectral

theorem shifted_bound {u : XY → XY} {k : NNReal} {e a b : ℝ}
    (hc : LocalChart u k (closedRegion (3/2))) (he : e ∈ Ioc (0:ℝ) (1/24))
    (hab : a^2+b^2 ≤ 1) :
    ∃ C : ℝ, ∀ x ∈ closedRegion 2, ∀ z : XY, z ≠ 0 →
      ‖density (x-z) * sample (deform u) (radialPart e a b) (x-z) (deform u x)‖ ≤
      C * invRadius 0 z := by
  obtain ⟨M,hM⟩ := (compact_closedRegion (3/2)).exists_bound_of_continuousOn
    Dust.Clock.density_smooth.continuous.continuousOn
  have hk : (k : ℝ) < 1 := NNReal.coe_lt_coe.mpr hc.small
  have hk' := sub_pos.mpr hk
  refine ⟨max M 0 * (2*π) * (2 / (1-(k:ℝ))),?_⟩
  intro x hx z hz
  by_cases hd : density (x-z) = 0
  · rw [hd,zero_mul,norm_zero]
    unfold invRadius
    positivity
  have hq := density_support (show x-z ∈ Function.support density from hd)
  have hp : x ∈ closedRegion 3 := by
    change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hx
    change x.1^2+x.2^2 ≤ (3:ℝ)^2
    linarith
  have hn : x-z ≠ x := by simpa using hz
  have hs := (hc.ring_sample he.1 he.2 hab).bound x hp _ hq hn
  have hi := hc.inv_bound x (x-z) hn
  have hr : invRadius x (x-z) = invRadius 0 z := by
    simp [invRadius]
  rw [hr] at hi
  rw [norm_mul,mul_assoc (max M 0 * (2*π)),mul_assoc (max M 0) (2*π)]
  exact mul_le_mul ((hM _ hq).trans (le_max_left _ _))
    (hs.trans (mul_le_mul_of_nonneg_left hi (by positivity))) (norm_nonneg _) (le_max_right _ _)

end Dust.Spectral
#print axioms Dust.Spectral.shifted_bound
