import Ring.Thin
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Real Set Metric Filter EuclideanGeometry
open scoped Topology
noncomputable section
namespace Dust.Finite
open Dust.Force

/-! The two angularly integrated force components converge to the
logarithmic force in mean square on the label disk. A scalar off-diagonal
limit suffices, via two applications of dominated convergence. -/
def project (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • EuclideanSpace.proj 0 + b • EuclideanSpace.proj 1

theorem project_log (a b : ℝ) (w : Plane → ℝ) (X : Plane → Plane) (p q : Plane) :
    project a b (logKernel w X p q) =
      w q * ((a * (X p-X q) 0 + b * (X p-X q) 1) / ((X p-X q) 0 ^ 2 + (X p-X q) 1 ^ 2)) := by
  have e : ‖X p - X q‖^2 = ((X p - X q) 0)^2 + ((X p - X q) 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  let y := logKernel w X p q
  change a * y 0 + b * y 1 = _
  simp only [y, logKernel, inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    PiLp.smul_apply, smul_eq_mul, one_mul, inv_pow, e, div_eq_mul_inv]
  ring

variable {a b R m W : ℝ} {X : Plane → Plane} {w : Plane → ℝ}
variable (hx : Measurable X) (hw : Measurable w)
    (hu : a^2 + b^2 ≤ 1) (hm : 0 < m) (hW : 0 ≤ W)
    (hwb : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W)
    (hr : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ ball 0 R, 1/2 ≤ 1 + ε * X p 0)
    (hs : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m * ‖p-q‖ ≤ ‖X p - X q‖)
include hx hw hu hm hW hwb hr hs

theorem field_limit {p : Plane} (hp : p ∈ ball 0 R) :
    Tendsto (fun ε => ∫ q in ball (0 : Plane) R, kernel ε a b X w p q) (𝓝[>] (0:ℝ))
      (𝓝 (project a b (∫ q in ball (0 : Plane) R, logKernel w X p q))) := by
  have hi := (dominated_force (logKernel_measurable hw hx) (C := W/m) (by positivity)
    (fun x hx' y hy hne => log_bound (hwb y hy) hm (hs x hx' y hy) hne) hp).1
  rw [← (project a b).integral_comp_comm hi]
  have hint := (show Integrable _ _ from (translated_envelope hp).1).const_mul (W * (2*π) / m)
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hint
  · filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ p] with q hq hne
    have hd := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).trans_le (hs p hp q hq)
    have e : ‖X p - X q‖^2 = ((X p - X q) 0)^2 + ((X p - X q) 1)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [project_log]
    exact (force_limit (s := X q 0) (x := (X p - X q) 0) (z := (X p - X q) 1) hu
      (e ▸ sq_pos_of_pos hd)).const_mul (w q)
  · exact Eventually.of_forall fun ε =>
      ((measurable_kernel (ε := ε) (a := a) (b := b) hx hw).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [hr, self_mem_nhdsWithin] with ε hr hε
    filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ p] with q hq hne
    change 0 < ε at hε
    have hpq := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have he := hs p hp q hq
    have hd := (mul_pos hm hpq).trans_le he
    have e : ‖X p - X q‖^2 = ((X p - X q) 0)^2 + ((X p - X q) 1)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hr' : 1/2 ≤ 1 + ε * X q 0 + ε * (X p - X q) 0 := by
      rw [PiLp.sub_apply]
      linarith only [hr p hp]
    have hh := force_bound (z := (X p - X q) 1) hε (hr q hq) hr' hu (e ▸ sq_pos_of_pos hd)
    rw [← e, Real.sqrt_sq hd.le] at hh
    rw [kernel, norm_mul]
    calc
      _ ≤ W * (2*π / ‖X p - X q‖) := mul_le_mul (hwb q hq) hh (norm_nonneg _) hW
      _ ≤ W * (2*π / (m * ‖p-q‖)) := by gcongr
      _ = (W * (2*π) / m) * ‖p-q‖⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- Mean-square convergence to the actual logarithmic vector field, tested
against an arbitrary fixed direction in the unit ball. -/
theorem field_limit_L2 :
    Tendsto (fun ε => ∫ p in ball (0 : Plane) R,
      ‖(∫ q in ball (0 : Plane) R, kernel ε a b X w p q) -
        project a b (∫ q in ball (0 : Plane) R, logKernel w X p q)‖ ^ 2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let C := W * (2*π) / m * budget R
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ ball (0 : Plane) R,
      ‖∫ q in ball (0 : Plane) R, kernel ε a b X w p q‖ ≤ C := by
    filter_upwards [hr, self_mem_nhdsWithin] with ε hR hε
    exact fun p hp => ((field_bound hx hw hε hu hm hW hwb hR hs).1 p hp).2
  have h0 := fun p hp => field_limit hx hw hu hm hW hwb hr hs (p := p) hp
  have hi : IntegrableOn (fun _ : Plane => (C+C)^2) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  nth_rw 3 [← integral_zero (μ := volume.restrict (ball (0 : Plane) R)) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)^2) _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    simpa using (((h0 p hp).sub
      (tendsto_const_nhds (x := project a b (∫ q in ball (0 : Plane) R, logKernel w X p q)))).norm.pow 2)
  · apply Eventually.of_forall
    intro ε
    have hF := (measurable_kernel (ε := ε) (a := a) (b := b) hx hw).integral_prod_right
      (ν := volume.restrict (ball (0 : Plane) R))
    have hG := (project a b).continuous.comp_stronglyMeasurable
      ((logKernel_measurable hw hx).integral_prod_right (ν := volume.restrict (ball (0 : Plane) R)))
    exact ((hF.sub hG).norm.pow 2).aestronglyMeasurable
  · filter_upwards [he] with ε h
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    have hb := le_of_tendsto (h0 p hp).norm (he.mono fun _ hh => hh p hp)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (h p hp) hb)) 2

theorem component_error_integrable :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), IntegrableOn (fun p =>
      ‖(∫ q in ball (0 : Plane) R, kernel ε a b X w p q) -
        project a b (∫ q in ball (0 : Plane) R, logKernel w X p q)‖ ^ 2)
      (ball (0 : Plane) R) := by
  let : IsFiniteMeasure (volume.restrict (ball (0 : Plane) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hG : MemLp (fun p => project a b (∫ q in ball (0 : Plane) R, logKernel w X p q))
      2 (volume.restrict (ball (0 : Plane) R)) := by
    apply MemLp.of_bound ((project a b).continuous.comp_stronglyMeasurable
      ((logKernel_measurable hw hx).integral_prod_right (ν := volume.restrict (ball (0 : Plane) R)))).aestronglyMeasurable
      (W * (2*π) / m * budget R)
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    apply le_of_tendsto (field_limit hx hw hu hm hW hwb hr hs hp).norm
    filter_upwards [hr, self_mem_nhdsWithin] with ε hR hε
    exact ((field_bound hx hw hε hu hm hW hwb hR hs).1 p hp).2
  filter_upwards [hr, self_mem_nhdsWithin] with ε hR hε
  exact (((field_bound hx hw hε hu hm hW hwb hR hs).2.sub hG).norm).integrable_sq

def vectorField (ε R : ℝ) (X : Plane → Plane) (w : Plane → ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 ![∫ q in ball (0 : Plane) R, kernel ε 1 0 X w p q,
                   ∫ q in ball (0 : Plane) R, kernel ε 0 1 X w p q]

omit hu in
theorem vector_field_limit_L2 :
    Tendsto (fun ε => ∫ p in ball (0 : Plane) R,
      ‖vectorField ε R X w p - (∫ q in ball (0 : Plane) R, logKernel w X p q)‖ ^ 2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h₁ : (1:ℝ)^2 + 0^2 ≤ 1 := by norm_num
  have h₂ : (0:ℝ)^2 + 1^2 ≤ 1 := by norm_num
  have h := (field_limit_L2 hx hw h₁ hm hW hwb hr hs).add (field_limit_L2 hx hw h₂ hm hW hwb hr hs)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [component_error_integrable hx hw h₁ hm hW hwb hr hs,
    component_error_integrable hx hw h₂ hm hW hwb hr hs] with ε i j
  rw [← integral_add i j]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have x (v : Plane) : project 1 0 v = v 0 := by
    change 1 * v 0 + 0 * v 1 = _
    ring
  have y (v : Plane) : project 0 1 v = v 1 := by
    change 0 * v 0 + 1 * v 1 = _
    ring
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, vectorField, x, y]

end Dust.Finite
#print axioms Dust.Finite.field_limit
#print axioms Dust.Finite.field_limit_L2
#print axioms Dust.Finite.vector_field_limit_L2
