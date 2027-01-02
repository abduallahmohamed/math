import Ring.PatchAssemble
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ}

theorem dyad_cover (hr : 1 ≤ r) (x : ℝ) (hx : r ≤ x) :
    ∃ j, dyad r j ≤ x ∧ x ≤ 2 * dyad r j := by
  have he : ∃ j, x < dyad r j := ((dyad_grows hr).eventually (eventually_gt_atTop x)).exists
  have hn := Nat.find_spec he
  cases hj : Nat.find he with
  | zero =>
    rw [hj] at hn
    simp only [dyad,pow_zero,one_mul] at hn
    linarith
  | succ j =>
    have hl := Nat.find_min he (show j < Nat.find he by omega)
    rw [hj,show dyad r (j+1) = 2*dyad r j by unfold dyad; rw [pow_succ]; ring] at hn
    exact ⟨j,le_of_not_gt hl,hn.le⟩

theorem shell_decay (hs : 3/2 < s) (hr : 1 ≤ r) {z : Pieces}
    (h : z ∈ shellSpace hs 4 r) (p : Domain) :
    (1+radial p.ofLp)^4 * ‖sobolevEmbed hs z.1 p‖ ≤
      max ((1+r)^4 * ‖sobolevEmbed hs z.1‖) (3^4 * (‖sobolevEmbed hs‖ * ‖z.2‖)) := by
  have hp := radius_nn p.ofLp
  rcases le_total (radial p.ofLp) r with hl|hl
  · apply le_max_of_le_left
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      ((sobolevEmbed hs z.1).norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  apply le_max_of_le_right
  obtain ⟨j,hj,hk⟩ := dyad_cover hr _ hl
  let R := dyad r j
  have hR : 1 ≤ R := hr.trans (dyad_bound hr j)
  have h0 : 0 < R := by linarith
  have he : radial (R⁻¹ • p).ofLp = R⁻¹ * radial p.ofLp := by
    rw [WithLp.ofLp_smul,radial_scale,abs_of_pos (inv_pos.mpr h0)]
  have hx := h j (R⁻¹ • p)
    (by rw [he,le_inv_mul_iff₀ h0,mul_one]; exact hj)
    (by rw [he,inv_mul_le_iff₀ h0]; change radial p.ofLp ≤ 2*R at hk; linarith)
  change sobolevEmbed hs (z.2 j) (R⁻¹ • p) = R^4 • sobolevEmbed hs z.1 (R • R⁻¹ • p) at hx
  rw [smul_inv_smul₀ h0.ne'] at hx
  calc
    _ ≤ (3*R)^4 * ‖sobolevEmbed hs z.1 p‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      change radial p.ofLp ≤ 2*R at hk
      linarith
    _ = 3^4 * ‖sobolevEmbed hs (z.2 j) (R⁻¹ • p)‖ := by
      rw [hx,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^4),mul_pow,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ((sobolevEmbed hs (z.2 j)).norm_coe_le_norm _).trans
        (((sobolevEmbed hs).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (z.2.norm_coe_le_norm j) (norm_nonneg _)))

end Dust.Spectral.Spatial
