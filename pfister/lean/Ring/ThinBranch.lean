import Ring.ThinRange
noncomputable section
open Filter Topology Set Metric
namespace Dust.Spectral
variable {n : ℕ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- Local persistence at each integer Sobolev order. The derivative takes
values in the symmetric subspace, included by mirrorIn. -/
theorem thin_branch (s : ℕ) (hs : 4 ≤ s) (hn : (s:ℝ) ≤ 2*n) :
    let h : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
    let b : 1 < (s:ℝ)-1 := by
      have : (4:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    ∀ u ∈ 𝓝 (0 : motionGraph h × ℝ),
    ∃ r : ℝ, 0 < r ∧ closedBall (0 : motionGraph h × ℝ) r ⊆ u ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      (∃! z, z ∈ closedBall (0 : motionGraph h × ℝ) r ∧ thinResidual b hn ⟨e,he⟩ z = 0) ∧
      ∀ z ∈ closedBall (0 : motionGraph h × ℝ) r, ∃ B : (motionGraph h × ℝ) ≃L[ℝ] (mirrorDisk h × ℝ),
        ∀ v, fderiv ℝ (thinResidual b hn ⟨e,he⟩) z v = mirrorIn h (B v) := by
  intro h b u hu
  have h4 : (4:ℝ) ≤ s := by exact_mod_cast hs
  have ha : 1 < (s:ℝ)-2 := by linarith
  obtain ⟨A,hA⟩ := linear_inverse s hs hn
  refine RestrictedJetLimit.persist_relative (mirrorIn h) A (thin_limit ha hn)
    (thin_range b hn) (flatResidual_smooth ha hn) (flatResidual_zero ha hn) ?_ hu
  intro x
  rw [(flatResidual_deriv ha hn).fderiv,hA x]
  rfl

end Dust.Spectral
