import Ring.ThinC1
import Ring.ScalingTest

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

/-- Simultaneously dilating a round cross-section and adjusting its weight.
The reference thickness 1/8 only certifies the starting geometry. -/
theorem thin_scaling :
    let x := roundBase (1/8) (by norm_num) le_rfl
    ∃ s ∈ 𝓝 (0 : ℝ × ℝ), IsOpen s ∧
      ∀ a b : ℝ, a^2+b^2 ≤ 1 →
      ContDiffOn ℝ 1 (flatField x scaling a b) s ∧
      TendstoUniformlyOn (ringField x scaling a b) (flatField x scaling a b) (𝓝[>] 0) s ∧
      TendstoUniformlyOn (fun ε => fderiv ℝ (ringField x scaling a b ε))
        (fderiv ℝ (flatField x scaling a b)) (𝓝[>] 0) s := by
  intro x
  have hb : ∀ p ∈ ball 0 2, ‖x.X p‖ ≤ 2 := fun _ hp => (mem_ball_zero_iff.mp hp).le
  have hv : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ∀ p ∈ ball (0:Plane) 2, ‖scaling.V v p‖ ≤ 2 := by
    intro v h p hp
    change ‖v.1 • p‖ ≤ 2
    rw [norm_smul]
    rw [Prod.norm_def] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le_iff.mp h).1).trans (mem_ball_zero_iff.mp hp).le
  have h (a b : ℝ) (hab : a^2+b^2 ≤ 1) := thin_c1 x scaling 2 hab
    (by norm_num) (by norm_num) zero_le_one hb hv
  refine ⟨interior (thinDomain x scaling 2), isOpen_interior.mem_nhds
    (h 1 0 (by norm_num)).1, isOpen_interior, ?_⟩
  intro a b hab
  exact ⟨(h a b hab).2.2.1, (h a b hab).2.2.2.1, (h a b hab).2.2.2.2.1⟩
end Dust.Finite
#print axioms Dust.Finite.thin_scaling
