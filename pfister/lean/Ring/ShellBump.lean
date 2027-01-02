import Ring.SpatialClassical
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open scoped ContDiff
namespace Dust.Spectral.Spatial

private theorem shell_between {a b c d : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hcd : c < d) :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, radial x ≤ a → χ x = 0) ∧
      (∀ x, b ≤ radial x → radial x ≤ c → χ x = 1) ∧
      (∀ x, d ≤ radial x → χ x = 0) := by
  let A : ContDiffBump (0 : Domain) := ⟨a,b,ha,hab⟩
  let B : ContDiffBump (0 : Domain) := ⟨c,d,hc,hcd⟩
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have he (x : Space) : dist (L x) 0 = radial x := by
    rw [dist_zero_right]
    change ‖(WithLp.toLp 2 x : Domain)‖ = _
    rw [EuclideanSpace.norm_eq]
    simp [radial,radiusSq,Dust.xy,Fin.sum_univ_three,Real.norm_eq_abs]
  refine ⟨fun x => (1 - A (L x)) * B (L x), ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.sub (A.contDiff.comp L.contDiff)).mul (B.contDiff.comp L.contDiff)
  · exact HasCompactSupport.mul_left (f := fun x => 1 - A (L x))
      (B.hasCompactSupport.comp_homeomorph L.toHomeomorph)
  · intro x hx
    simp only [A.one_of_mem_closedBall (Metric.mem_closedBall.mpr ((he x).trans_le hx)),
      sub_self,zero_mul]
  · intro x hx hy
    simp only [A.zero_of_le_dist (hx.trans_eq (he x).symm),
      B.one_of_mem_closedBall (Metric.mem_closedBall.mpr ((he x).trans_le hy)),sub_zero,one_mul]
  · intro x hx
    simp only [B.zero_of_le_dist (hx.trans_eq (he x).symm),mul_zero]

theorem shell_bump : ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ x, radial x ≤ 1/2 → χ x = 0) ∧
    (∀ x, 3/4 ≤ radial x → radial x ≤ 5 → χ x = 1) ∧
    (∀ x, 6 ≤ radial x → χ x = 0) := by
  apply shell_between <;> norm_num

theorem shell_outer : ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ x, radial x ≤ 1/4 → χ x = 0) ∧
    (∀ x, 1/2 ≤ radial x → radial x ≤ 6 → χ x = 1) ∧
    (∀ x, 8 ≤ radial x → χ x = 0) := by
  apply shell_between <;> norm_num

end Dust.Spectral.Spatial

