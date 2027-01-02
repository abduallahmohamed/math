import Ring.FieldLimit
import Ring.Moving
import Ring.UniformIntegral

open MeasureTheory Real Set Metric Filter Topology
noncomputable section
namespace Dust.Finite
open Dust.Force

/-! Uniform over arbitrary parameter families. The maps need only be measurable
in disk labels. No regularity in the index or convergence of the weights is used. -/

def projectedLog (a b : ℝ) (X : Plane → Plane) (w : Plane → ℝ) : DiskKernel :=
  fun p q => project a b (logKernel w X p q)

variable {B m R W : ℝ}

/-- At each separated pair, the two kernels approach one another even if
the configuration, weights and direction are reselected at each thickness. -/
theorem kernel_selected_limit {X : ℝ → Plane → Plane} {w : ℝ → Plane → ℝ}
    {a b : ℝ → ℝ} {p q : Plane} (hn : q ≠ p) (hm : 0 < m) (hW : 0 ≤ W)
    (hu : ∀ ε, a ε ^ 2 + b ε ^ 2 ≤ 1)
    (hxp : ∀ ε, ‖X ε p‖ ≤ B) (hxq : ∀ ε, ‖X ε q‖ ≤ B)
    (hw : ∀ ε, ‖w ε q‖ ≤ W) (hs : ∀ ε, m * ‖p - q‖ ≤ ‖X ε p - X ε q‖) :
    Tendsto (fun ε => kernel ε (a ε) (b ε) (X ε) (w ε) p q -
      projectedLog (a ε) (b ε) (X ε) (w ε) p q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let K := closedBall (0 : Plane × Plane × ℝ × ℝ) (max B 1) ∩
    {u | m * ‖p - q‖ ≤ ‖u.1 - u.2.1‖} ∩ {u | u.2.2.1 ^ 2 + u.2.2.2 ^ 2 ≤ 1}
  have hc : IsCompact K := by
    refine ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const ?_)).inter_right
      (isClosed_le ?_ continuous_const)
    all_goals fun_prop
  have hmem (ε : ℝ) : (X ε p, X ε q, a ε, b ε) ∈ K := by
    refine ⟨⟨?_, hs ε⟩, hu ε⟩
    simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    have ha : |a ε| ≤ 1 := by nlinarith [hu ε, sq_nonneg (b ε), sq_abs (a ε)]
    have hb : |b ε| ≤ 1 := by nlinarith [hu ε, sq_nonneg (a ε), sq_abs (b ε)]
    exact ⟨(hxp ε).trans (le_max_left _ _), (hxq ε).trans (le_max_left _ _),
      ha.trans (le_max_right _ _), hb.trans (le_max_right _ _)⟩
  have hd (u : Plane × Plane × ℝ × ℝ) (h : u ∈ K) :
      0 < (u.1-u.2.1) 0 ^ 2 + (u.1-u.2.1) 1 ^ 2 := by
    have g := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le h.1.2
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using sq_pos_of_pos g
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have h := force_uniform_compact (S := fun u => u.2.1 0)
    (X := fun u => (u.1 - u.2.1) 0) (Z := fun u => (u.1 - u.2.1) 1)
    (A := fun u => u.2.2.1) (B := fun u => u.2.2.2) hc
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ h => h.2) hd (δ := δ / (W+1)) (by positivity)
  filter_upwards [h] with ε he
  rw [dist_zero_right, kernel, projectedLog, project_log, ← mul_sub, norm_mul]
  have ht := (lt_div_iff₀' (show 0 < W+1 by positivity)).mp (he _ (hmem ε))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((hw ε).trans
    (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)) ht

/-- Uniform control of the finite kernels by the integrable disk envelope. -/
theorem kernel_uniform_bound {ι : Type*} {X : ι → Plane → Plane} {w : ι → Plane → ℝ}
    {a b : ι → ℝ} (hm : 0 < m) (hW : 0 ≤ W)
    (hu : ∀ i, a i ^ 2 + b i ^ 2 ≤ 1)
    (hb : ∀ i, ∀ p ∈ ball 0 R, ‖X i p‖ ≤ B)
    (hw : ∀ i, ∀ q ∈ ball 0 R, ‖w i q‖ ≤ W)
    (hs : ∀ i, ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m * ‖p-q‖ ≤ ‖X i p - X i q‖) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i,
      BoundedDisk R (W * (2*π) / m) (kernel ε (a i) (b i) (X i) (w i)) := by
  have ht : Tendsto (fun ε : ℝ => ε * B) (𝓝[>] (0:ℝ)) (𝓝 (0 * B)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const B)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds
    (show 0 * B < 1/2 by norm_num))] with ε hε he
  change 0 < ε at hε
  intro i p hp q hq hne
  have hr (y : Plane) (hy : y ∈ ball 0 R) : 1/2 ≤ 1 + ε * X i y 0 := by
    have h0 : |X i y 0| ≤ B := (PiLp.norm_apply_le _ _).trans (hb i y hy)
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp h0).1 hε.le
    linarith only [h1, show ε * B < 1/2 from he]
  have hpq := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hd := (mul_pos hm hpq).trans_le (hs i p hp q hq)
  have e : ‖X i p - X i q‖^2 = ((X i p - X i q) 0)^2 + ((X i p - X i q) 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hr' : 1/2 ≤ 1 + ε * X i q 0 + ε * (X i p - X i q) 0 := by
    rw [PiLp.sub_apply]
    linarith only [hr p hp]
  have hh := force_bound (z := (X i p - X i q) 1) hε (hr q hq) hr' (hu i) (e ▸ sq_pos_of_pos hd)
  rw [← e, Real.sqrt_sq hd.le] at hh
  rw [kernel, norm_mul]
  calc
    _ ≤ W * (2*π / ‖X i p - X i q‖) := mul_le_mul (hw i q hq) hh (norm_nonneg _) hW
    _ ≤ W * (2*π / (m * ‖p-q‖)) := by gcongr; exact hs i p hp q hq
    _ = (W * (2*π) / m) * ‖p-q‖⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- Mean-square convergence is uniform on all bounded, uniformly separated
measurable configurations, bounded measurable weights, and unit-ball directions. -/
theorem uniform_force {ι : Type*} {X : ι → Plane → Plane} {w : ι → Plane → ℝ}
    {a b : ι → ℝ} (hx : ∀ i, Measurable (X i)) (hw : ∀ i, Measurable (w i))
    (hm : 0 < m) (hW : 0 ≤ W) (hu : ∀ i, a i ^ 2 + b i ^ 2 ≤ 1)
    (hb : ∀ i, ∀ p ∈ ball 0 R, ‖X i p‖ ≤ B)
    (hwb : ∀ i, ∀ q ∈ ball 0 R, ‖w i q‖ ≤ W)
    (hs : ∀ i, ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m * ‖p-q‖ ≤ ‖X i p - X i q‖)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, IntegrableOn
      (fun p => ‖fieldError R (kernel ε (a i) (b i) (X i) (w i))
        (projectedLog (a i) (b i) (X i) (w i)) p‖^2) (ball 0 R) ∧
      squaredError R (kernel ε (a i) (b i) (X i) (w i))
        (projectedLog (a i) (b i) (X i) (w i)) < η := by
  refine uniform_integral (C := W * (2*π) / m)
    (K := fun ε i => kernel ε (a i) (b i) (X i) (w i))
    (J := fun i => projectedLog (a i) (b i) (X i) (w i))
    (by positivity) (fun _ i => measurable_kernel (hx i) (hw i))
    (fun i => (project (a i) (b i)).continuous.comp_stronglyMeasurable
      (logKernel_measurable (hw i) (hx i))) (kernel_uniform_bound hm hW hu hb hwb hs) ?_ hη
  intro f p hp q hq hn
  exact kernel_selected_limit (X := X ∘ f) (w := w ∘ f) (a := a ∘ f) (b := b ∘ f) hn hm hW
    (fun ε => hu (f ε)) (fun ε => hb (f ε) p hp) (fun ε => hb (f ε) q hq)
    (fun ε => hwb (f ε) q hq) (fun ε => hs (f ε) p hp q hq)

end Dust.Finite
#print axioms Dust.Finite.uniform_force
