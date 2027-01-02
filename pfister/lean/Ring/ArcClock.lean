import Ring.CollarOrbit
import Ring.HalfTurn

open Dust.Finite Dust.Clock Real Set Filter Topology
namespace Dust.Spectral

lemma vacuum_speed {x : XY} (hx : 1 < rad x) :
    speedSq x = (x.1^2 + x.2^2)⁻¹ := by
  have h := normalizedWeight_spec.1
  have hc : Continuous (fun t => normalizedWeight t * t) := h.cont.mul continuous_id
  have hz : (∫ t in (1:ℝ)..rad x, normalizedWeight t * t) = 0 := by
    have he : EqOn (fun t => normalizedWeight t * t) (fun _ => (0:ℝ)) (uIcc 1 (rad x)) := by
      rw [uIcc_of_le hx.le]
      intro t ht
      simp [h.vacuum t ht.1]
    rw [intervalIntegral.integral_congr he]
    simp
  have hm : mass normalizedWeight (rad x) = 1 := by
    rw [mass, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 (rad x)),hz,add_zero]
    exact normalizedWeight_spec.2.2
  rw [speedSq,p,ite_eq_right (zero_lt_one.trans hx).ne',hm,one_div,rad,
    sq_sqrt (by positivity)]

set_option maxHeartbeats 500000 in
private lemma vacuum_diff (x v : XY) (r : ℝ) (hr0 : 0 < r) (hs : x.1^2+x.2^2 = r^2) :
    fderiv ℝ (fun y : XY => r^2 • ((y.1^2+y.2^2)⁻¹ • (-y))) x v =
      ((2*x.1*v.1+2*x.2*v.2)/r^2) • x - v := by
  have hd := hasFDerivAt_id (𝕜:=ℝ) x
  have hg := (hd.fst.pow 2).fun_add (hd.snd.pow 2)
  have hn : x.1^2+x.2^2 ≠ 0 := by rw [hs]; positivity
  have hf := (((hasDerivAt_inv hn).comp_hasFDerivAt x hg).fun_smul hd.fun_neg).fun_const_smul (r^2)
  erw [hf.fderiv]
  simp [hs]
  ext <;> simp <;> field_simp <;> ring


/-- The normalized radial acceleration linearizes on the collar to
reflection across the radial line. -/
theorem arc_clock {r : ℝ} (hr : r ∈ Ioc (3/2:ℝ) 2) (θ : ℝ) (v : XY) :
    let x := turnXY θ (r,0)
    fderiv ℝ (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (-y))) x v =
      (vacuumODE θ (v,0)).2 := by
  intro x
  have hr0 : 0 < r := by linarith [hr.1]
  have h0 : rad (r,0) = r := by simp [rad,Real.sqrt_sq hr0.le]
  have h1 : 1 < rad (r,0) := by rw [h0]; linarith [hr.1]
  have hx : rad x = r := (rad_turnXY θ (r,0)).trans h0
  have hs : x.1^2+x.2^2 = r^2 := by
    rw [← hx,rad,sq_sqrt (by positivity)]
  have he : (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (-y))) =ᶠ[𝓝 x]
      (fun y : XY => r^2 • ((y.1^2+y.2^2)⁻¹ • (-y))) := by
    filter_upwards [rad_cont.continuousAt.eventually
      (lt_mem_nhds (show 1 < rad x by rw [hx]; linarith [hr.1]))] with y hy
    simp [vacuum_speed h1,vacuum_speed (x:=y) hy]
  rw [he.fderiv_eq,vacuum_diff x v r hr0 hs]
  ext <;> simp [x,turnXY,vacuumODE,radialA] <;> field_simp

end Dust.Spectral
