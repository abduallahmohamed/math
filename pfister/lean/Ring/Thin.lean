import Ring.Finite
import Ring.Rescale
import Ring.Primitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Limit of the actual thin ring. Substituting the angle parameter εt
isolates the peak which would disappear in a fixed-angle pointwise limit. -/
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Dust.Finite

def zoom (ε s a b x z t : ℝ) :=
  ε * (Ioc (0 : ℝ) 1).indicator (component ε (1+ε*s) a b x z) (ε*t)

theorem zoom_integral {ε : ℝ} (he : 0 < ε) (s a b x z : ℝ) :
    (∫ t in Ioi (0:ℝ), zoom ε s a b x z t) = force ε (1+ε*s) a b x z := by
  unfold zoom force
  rw [integral_const_mul, ← smul_eq_mul, integral_comp_mul_left_Ioi' _ 0 he,
    mul_zero, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]

def major (d t : ℝ) := (π / min d 1) * (1+t^2)⁻¹

theorem major_int (d : ℝ) : Integrable (major d) :=
  integrable_inv_one_add_sq.const_mul _

theorem zoom_bound {ε s a b x z t : ℝ} (he : 0 < ε) (hu : a^2+b^2 ≤ 1)
    (hd : 0 < x^2+z^2) (hS : 1/2 ≤ 1+ε*s) (hR : 1/2 ≤ 1+ε*s+ε*x) :
    ‖zoom ε s a b x z t‖ ≤ major (x^2+z^2) t := by
  have hm := lt_min hd zero_lt_one
  unfold zoom
  by_cases ht : ε*t ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem ht, norm_mul, Real.norm_of_nonneg he.le]
    have hc : (ε*t)^2 ≤ chord (ε*t) :=
      pow_le_pow_left₀ ht.1.le (le_sin_mul ht.1.le ht.2) 2
    have hp : 1 ≤ 4*(1+ε*s)*(1+ε*s+ε*x) := by
      linarith only [mul_le_mul hS hR (by norm_num) (by linarith)]
    have hsep : ε^2 * (min (x^2+z^2) 1 * (1+t^2)) ≤ sep ε (1+ε*s) x z (ε*t) := by
      unfold sep
      linarith only [mul_le_mul_of_nonneg_left (min_le_left (x^2+z^2) 1) (sq_nonneg ε),
        mul_le_mul_of_nonneg_left (min_le_right (x^2+z^2) 1) (sq_nonneg (ε*t)),
        hc, mul_le_mul_of_nonneg_right hp ((sq_nonneg _).trans hc)]
    have pos := lt_of_lt_of_le (by positivity) hsep
    apply (mul_le_mul_of_nonneg_left (pointwise he hu pos) he.le).trans
    unfold major
    rw [← mul_div_assoc, ← div_eq_mul_inv, div_div]
    field_simp
    linarith only [hsep, mul_le_mul_of_nonneg_left hsep pi_pos.le]
  · rw [indicator_of_notMem ht, mul_zero, norm_zero]
    unfold major
    positivity

theorem radii_eventually (s x : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 1/2 ≤ 1+ε*s ∧ 1/2 ≤ 1+ε*s+ε*x := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := (1:ℝ))).add (hi.mul_const s)
  have k := h.add (hi.mul_const x)
  exact (h.eventually (le_mem_nhds (by norm_num))).and
    (k.eventually (le_mem_nhds (by norm_num)))

theorem force_limit {s x z a b : ℝ} (hu : a^2+b^2 ≤ 1) (hd : 0 < x^2 + z^2) :
    Tendsto (fun ε => force ε (1+ε*s) a b x z) (𝓝[>] (0:ℝ))
      (𝓝 ((a*x+b*z)/(x^2+z^2))) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rw [← limit_integral hd]
  refine Tendsto.congr' (f₁ := fun ε => ∫ t in Ioi (0:ℝ), zoom ε s a b x z t) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact zoom_integral he s a b x z
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun ε t => zoom ε s a b x z t)
    (major (x^2+z^2)) ?_ ?_ (major_int _).integrableOn ?_
  · apply Eventually.of_forall
    intro ε
    apply Measurable.aestronglyMeasurable
    have hcomp : Measurable (component ε (1+ε*s) a b x z) := by
      unfold component sep chord
      fun_prop
    exact measurable_const.mul ((hcomp.indicator measurableSet_Ioc).comp
      (measurable_const.mul measurable_id))
  · filter_upwards [self_mem_nhdsWithin, radii_eventually s x] with ε he hr
    exact ae_of_all _ (fun _ => zoom_bound he hu hd hr.1 hr.2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply (rescale_limit (s := s) (t := t) (a := a) (b := b) hd).congr'
    filter_upwards [self_mem_nhdsWithin,
      (hi.mul_const t).eventually (gt_mem_nhds (show 0*t < 1 by simp))] with ε he hε
    have hmem : ε*t ∈ Ioc (0:ℝ) 1 := ⟨mul_pos he ht, hε.le⟩
    simp only [zoom, indicator_of_mem hmem]
end Dust.Finite
#print axioms Dust.Finite.force_limit
