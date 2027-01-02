import Ring.SpatialScalar
import Ring.SpatialReal
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {s : ℝ}

def chartCost (hs : 3/2 < s-1) := ∑ k, ‖sobolevEmbed hs‖ * ‖diff s k‖

theorem chartCost_nonneg (hs : 3/2 < s-1) : 0 ≤ chartCost hs :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem scalar_bound (hs : 3/2 < s-1) (a : Coeff) (x v : Space) :
    ‖fderiv ℝ (scalar (show 3/2 < s by linarith) a) x v‖ ≤
      chartCost hs * ‖a‖ * ‖v‖ := by
  rw [direction_spatial,chartCost,Finset.sum_mul,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [scalar_partial hs,norm_mul,mul_comm ‖v k‖,mul_assoc ‖sobolevEmbed hs‖]
  apply mul_le_mul _ (norm_le_pi_norm v k) (norm_nonneg _) (by positivity)
  let b := sobolevEmbed hs (diff s k a)
  exact (Complex.abs_re_le_norm (b (WithLp.toLp 2 x))).trans
    ((b.norm_coe_le_norm _).trans (((sobolevEmbed hs).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((diff s k).le_opNorm _) (norm_nonneg _))))

def chartDisplace (h : 3/2 < s) : realVec h →ₗ[ℝ] (Space → Space) where
  toFun u x i := scalar h (u.val i) x
  map_add' := by
    intro u v
    funext x i
    simp [scalar]
  map_smul' := by
    intro c u
    funext x i
    simp [scalar]

theorem chartDisplace_c1 (hs : 3/2 < s-1) (u : realVec (show 3/2 < s by linarith)) :
    ContDiff ℝ 1 (chartDisplace (show 3/2 < s by linarith) u) :=
  contDiff_pi.mpr fun i => scalar_c1 hs (u.val i)

end Dust.Spectral.Spatial
