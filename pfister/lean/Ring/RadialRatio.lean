import Ring.RadialTriangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology
namespace Dust.Spectral

/-- A fixed translation changes the radius by a vanishing relative error. -/
theorem radial_ratio (y : Space) :
    Tendsto (fun x => radial x / radial (x-y)) (comap radial atTop) (𝓝 1) := by
  have h : Tendsto radial (comap radial atTop) atTop := tendsto_comap
  have he : Tendsto (fun x => (radial (x-y) - radial x) / radial x)
      (comap radial atTop) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := radial y)).div_atTop h)
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right (radial_abs_sub x y) hx.le
  have hs : Tendsto (fun x => radial (x-y) / radial x) (comap radial atTop) (𝓝 1) := by
    have ha := he.add_const 1
    rw [zero_add] at ha
    refine ha.congr' ?_
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with x hx
    rw [sub_div, div_self hx.ne', sub_add_cancel]
  simpa only [inv_div, inv_one] using hs.inv₀ one_ne_zero

/-- Translation leaves the leading gradient term unchanged, even when
the observation direction varies along the limit. -/
theorem direction_diff (y : Space) (k : Fin 3) :
    Tendsto (fun x => (radial x)^2 * ((x-y) k / radial (x-y)^3) - x k / radial x)
      (comap radial atTop) (𝓝 0) := by
  have h : Tendsto radial (comap radial atTop) atTop := tendsto_comap
  have hc := (radial_ratio y).pow 3
  rw [one_pow] at hc
  have hd : Tendsto (fun x => ((radial x / radial (x-y))^3 - 1) * (x k / radial x))
      (comap radial atTop) (𝓝 0) := by
    have ha := (hc.sub_const 1).abs
    rw [sub_self, abs_zero] at ha
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hx]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hx).mpr (coord_le_radial x k))
  have ht := hd.sub (hc.mul ((tendsto_const_nhds (x := y k)).div_atTop h))
  rw [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with x hx
  rw [Pi.sub_apply, div_pow]
  simp only [div_eq_mul_inv]
  field_simp
  ring

end Dust.Spectral
