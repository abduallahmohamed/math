import Ring.GaugeCutoff

noncomputable section
open MeasureTheory Filter Topology
namespace Dust.Gauge
set_option maxHeartbeats 900000

private lemma cross_bound {d f m s a t b : ℝ}
    (hn : 0 ≤ m) (hp : 0 ≤ s) (hb : f^2 ≤ m * s) (hd : ‖d‖ ≤ b) :
    -(2*a*(t*d)*f) ≤ a^2*s/6 + 6*t^2*b^2*m := by
  have hd' : d^2 ≤ b^2 := by
    apply sq_le_sq.mpr
    exact (show |d| ≤ b by simpa using hd).trans (le_abs_self _)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (4*a^2*t^2)*(d^2*f^2) := by ring
    _ ≤ (4*a^2*t^2)*(b^2*(m*s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd' hb (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by linarith only [sq_nonneg (a^2*s/6 - 6*t^2*b^2*m)]

private lemma weighted_limit (φ : ContDiffBump (0 : Space)) {v : Space → ℝ}
    (hv : Integrable v) :
    Tendsto (fun t : ℝ => ∫ x, φ (t • x)^2 * v x) (𝓝[>] 0) (𝓝 (∫ x, v x)) := by
  have hφ : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖v x‖) _ _ hv.norm
  · filter_upwards with x
    have hc : Continuous (fun t : ℝ => φ (t • x)^2 * v x) :=
      ((φ.continuous.comp (continuous_id.smul continuous_const)).fun_pow 2).mul continuous_const
    simpa [hφ] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  · filter_upwards with t
    exact ((φ.continuous.comp (continuous_id.const_smul t)).fun_pow 2).aestronglyMeasurable.mul
      hv.aestronglyMeasurable
  · filter_upwards with t
    filter_upwards with x
    rw [norm_mul,norm_pow,Real.norm_of_nonneg φ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ φ.nonneg φ.le_one)

theorem coercive_zero {f g : Fin 3 → Space → ℝ} {m : Space → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i x, HasLineDerivAt ℝ (f i) (g i x) x (e i))
    (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) (hp : ∀ x, 0 ≤ ∑ i, g i x)
    (hb : ∀ i x, (f i x)^2 ≤ m x * (∑ j, g j x)) : ∀ x, ∑ i, g i x = 0 := by
  let φ : ContDiffBump (0 : Space) := ⟨1,2,by norm_num,by norm_num⟩
  let d := fun (i : Fin 3) (x : Space) => fderiv ℝ φ x (e i)
  have dc (i : Fin 3) : Continuous (d i) :=
    ((φ.contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const
  have dk (i : Fin 3) : HasCompactSupport (d i) := φ.hasCompactSupport.fderiv_apply ℝ (e i)
  choose B hB using fun i => (dk i).exists_bound_of_continuous (dc i)
  let K := 12 * ∑ i, (B i)^2
  let s := fun y => ∑ i, g i y
  have sc : Continuous s := continuous_finsetSum _ fun i _ => hg i
  intro x
  by_contra hx
  let ψ : ContDiffBump x := ⟨1,2,by norm_num,by norm_num⟩
  let v := fun y => ψ y * s y
  have vc : Continuous v := ψ.continuous.mul sc
  have vi : Integrable v := vc.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
  have vp : 0 < ∫ y, v y := by
    apply integral_pos_of_integrable_nonneg_ne_zero vc vi (x := x)
      (fun y => mul_nonneg ψ.nonneg (hp y))
    simpa [v,s,ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)] using hx
  have key (t : ℝ) (ht : 0 < t) :
      (∫ y, φ (t • y)^2 * v y) ≤ K * t^2 * ∫ y, m y := by
    let a := fun y : Space => φ (t • y)
    let W := fun i y => 2 * a y * (t * d i (t • y)) * f i y + a y^2 * g i y
    have ac : Continuous a := φ.continuous.comp (continuous_id.const_smul t)
    have ak : HasCompactSupport a :=
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')
    have ak2 : HasCompactSupport (fun y => a y^2) := by
      simp_rw [sq]
      exact ak.mul_right
    have wi (i : Fin 3) : Integrable (W i) := by
      have hdc : Continuous (fun y : Space => d i (t • y)) :=
        (dc i).comp (continuous_id.const_smul t)
      apply Continuous.integrable_of_hasCompactSupport
      · unfold W
        exact ((((continuous_const.mul ac).mul (continuous_const.mul hdc)).mul (hf i))).add
          ((ac.fun_pow 2).mul (hg i))
      · exact ((ak.mul_left.mul_right).mul_right).add ak2.mul_right
    have wz (i : Fin 3) : (∫ y, W i y) = 0 := by
      apply integral_partial_zero (f := fun y => a y^2 * f i y) (i := i)
        (((ac.fun_pow 2).mul (hf i)).integrable_of_hasCompactSupport ak2.mul_right) (wi i)
      intro y
      let L := t • ContinuousLinearMap.id ℝ Space
      have ha : HasLineDerivAt ℝ a (t * d i (t • y)) y (e i) := by
        have hl := (((φ.contDiff (n := 1)).differentiable (by simp) (L y)).hasFDerivAt.comp y
          L.hasFDerivAt).hasLineDerivAt (e i)
        simpa [Function.comp_def,L,a,d] using hl
      have h1 := hd i y
      unfold HasLineDerivAt at ha h1 ⊢
      simpa [W] using (ha.pow 2).fun_mul h1
    have wc (y : Space) : a y^2 * v y ≤ 2 * (∑ i, W i y) + K * t^2 * m y := by
      have h (i : Fin 3) := cross_bound (a := a y) (t := t) (hn y) (hp y) (hb i y)
        (hB i (t • y))
      have le : v y ≤ s y := mul_le_of_le_one_left (hp y) ψ.le_one
      apply (mul_le_mul_of_nonneg_left le (sq_nonneg (a y))).trans
      simp only [s,W,K,Fin.sum_univ_three] at h ⊢
      linarith only [h 0,h 1,h 2]
    have sw := integrable_finsetSum Finset.univ (fun i _ => wi i)
    have av : Integrable (fun y => a y^2 * v y) :=
      ((ac.fun_pow 2).mul vc).integrable_of_hasCompactSupport ak2.mul_right
    have h := integral_mono av ((sw.const_mul 2).add (hm.const_mul (K*t^2))) wc
    simp only [Pi.add_apply] at h
    rw [integral_add (sw.const_mul 2) (hm.const_mul (K*t^2)),integral_const_mul,
      integral_const_mul,integral_finsetSum _ (fun i _ => wi i)] at h
    simpa only [wz,Finset.sum_const_zero,mul_zero,zero_add] using h
  have hc : Continuous (fun t : ℝ => K * t^2 * ∫ y, m y) := by fun_prop
  have hl := le_of_tendsto_of_tendsto (weighted_limit φ vi)
    (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    (eventually_mem_nhdsWithin.mono fun t ht => key t ht)
  exact vp.not_ge (by simpa using hl)

end Dust.Gauge
