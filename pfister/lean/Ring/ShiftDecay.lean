import Ring.NewtonMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology
namespace Dust.Spectral

/-- For a fixed shift, the fourth-order weight still absorbs two powers
of the observation radius. -/
theorem shifted_weight_zero {n : ℕ} (hn : n ≤ 2) (z : Space) :
    Tendsto (fun x => radial x ^ n * massWeight (x-z)) (comap radial atTop) (𝓝 0) := by
  have h : Tendsto radial (comap radial atTop) atTop := tendsto_comap
  have hd := ((tendsto_const_nhds (x := (16 : ℝ))).div_atTop h).div_atTop h
  refine squeeze_zero' (Eventually.of_forall fun x =>
    mul_nonneg (pow_nonneg (radius_nn x) n) (massWeight_nn (x-z))) ?_ hd
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (2 * radial z))] with x hx hz
  have hr : 0 < radial x := one_pos.trans_le hx
  have hb : radial x / 2 ≤ 1 + radial (x-z) := by
    linarith [(abs_le.mp (radial_abs_sub x z)).1]
  have hw : massWeight (x-z) ≤ ((radial x / 2)⁻¹)^4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ((half_pos hr).le.trans hb))
      (inv_anti₀ (half_pos hr) hb) 4
  refine (mul_le_mul (pow_le_pow_right₀ hx hn) hw (massWeight_nn (x-z))
    (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp; ring)

end Dust.Spectral
