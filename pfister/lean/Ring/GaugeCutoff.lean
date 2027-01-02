import Ring.Gauge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open MeasureTheory Filter Topology
namespace Dust.Gauge

private lemma dilate_integrable {φ v : Space → ℝ} (hp : Continuous φ)
    (hk : HasCompactSupport φ) (hv : Integrable v) (t : ℝ) :
    Integrable (fun x => φ (t • x) * v x) := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hp
  exact hv.bdd_mul (hp.comp (continuous_id.const_smul t)).aestronglyMeasurable
    (.of_forall fun x => hM (t • x))

private lemma dilate_continuous {φ v : Space → ℝ} (hp : Continuous φ)
    (hk : HasCompactSupport φ) (hv : Integrable v) :
    Continuous (fun t : ℝ => ∫ x, φ (t • x) * v x) := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hp
  apply continuous_of_dominated
    (fun t => (dilate_integrable hp hk hv t).aestronglyMeasurable) _ (hv.norm.const_mul M)
  · filter_upwards with x
    exact (hp.comp (continuous_id.smul continuous_const)).mul continuous_const
  · intro t
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

private lemma dilate_line (φ : ContDiffBump (0 : Space)) (i : Fin 3) (t : ℝ) (x : Space) :
    HasLineDerivAt ℝ (fun y => φ (t • y)) (t * fderiv ℝ φ (t • x) (e i)) x (e i) := by
  let L := t • ContinuousLinearMap.id ℝ Space
  have hd := (((φ.contDiff (n := 1)).differentiable (by simp) (L x)).hasFDerivAt.comp x
    L.hasFDerivAt).hasLineDerivAt (e i)
  simpa [Function.comp_def,L] using hd

/-- Integrable flux and integrable total divergence suffice. Each component
derivative only needs local continuity, since it is cut off before integrating. -/
theorem integral_div_zero {f g : Fin 3 → Space → ℝ} (hf : ∀ i, Integrable (f i))
    (hg : ∀ i, Continuous (g i))
    (hd : ∀ i x, HasLineDerivAt ℝ (f i) (g i x) x (e i))
    (hs : Integrable (fun x => ∑ i, g i x)) : (∫ x, ∑ i, g i x) = 0 := by
  let φ : ContDiffBump (0 : Space) := ⟨1,2,by norm_num,by norm_num⟩
  let d := fun (i : Fin 3) (x : Space) => fderiv ℝ φ x (e i)
  have dc (i : Fin 3) : Continuous (d i) :=
    ((φ.contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const
  have dk (i : Fin 3) : HasCompactSupport (d i) := φ.hasCompactSupport.fderiv_apply ℝ (e i)
  let fluxTerm := fun t : ℝ => ∑ i, ∫ x, d i (t • x) * f i x
  let bulkTerm := fun t : ℝ => ∫ x, φ (t • x) * ∑ i, g i x
  have hc : Continuous fluxTerm :=
    continuous_finsetSum _ fun i _ => dilate_continuous (dc i) (dk i) (hf i)
  have hb : Continuous bulkTerm := dilate_continuous φ.continuous φ.hasCompactSupport hs
  have hz (t : ℝ) (ht : 0 < t) : t * fluxTerm t + bulkTerm t = 0 := by
    have hk : HasCompactSupport (fun y : Space => φ (t • y)) :=
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')
    have hgi (i : Fin 3) : Integrable (fun x => φ (t • x) * g i x) :=
      ((φ.continuous.comp (continuous_id.const_smul t)).mul (hg i)).integrable_of_hasCompactSupport
        hk.mul_right
    unfold bulkTerm fluxTerm
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hgi i),← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have hfi := dilate_integrable (dc i) (dk i) (hf i) t
    rw [← integral_const_mul,← integral_add (hfi.const_mul t) (hgi i)]
    apply integral_partial_zero (dilate_integrable φ.continuous φ.hasCompactSupport (hf i) t)
      ((hfi.const_mul t).add (hgi i)) (i := i)
    intro x
    have h1 := dilate_line φ i t x
    have h2 := hd i x
    unfold HasLineDerivAt at *
    simpa [d,mul_assoc] using h1.fun_mul h2
  have ht : Tendsto (fun t : ℝ => t * fluxTerm t + bulkTerm t) (𝓝[>] 0)
      (𝓝 (0 * fluxTerm 0 + bulkTerm 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.mul hc).add hb).continuousAt
  have he := tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (show (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝[>] 0] (fun t => t * fluxTerm t + bulkTerm t) from
      eventually_mem_nhdsWithin.mono fun t ht => (hz t ht).symm))
  have h0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  simpa [bulkTerm,h0] using he

end Dust.Gauge
