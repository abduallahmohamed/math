import Ring.VariationBound

/-! Joint thin-limit convergence of the first variation for moving separated pairs. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite

private theorem scaled_variation_moving {ι : Type*} {l : Filter ι}
    {E S X Z : ι → ℝ} {s x z a b v u w t : ℝ}
    (hE : Tendsto E l (𝓝[>] 0)) (hS : Tendsto S l (𝓝 s))
    (hX : Tendsto X l (𝓝 x)) (hZ : Tendsto Z l (𝓝 z)) (hd : 0 < x^2+z^2) :
    Tendsto (fun i => E i * variation (E i) (1+E i*S i) a b (X i) (Z i) v u w (E i*t)) l
      (𝓝 (π*(a*u+b*w) / ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)) -
      π*(a*x+b*z) / ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)) *
        (3*(x*u+z*w)/(x^2+z^2+(π*t)^2)))) := by
  have e := tendsto_nhdsWithin_iff.mp hE
  have dp : 0 < x^2+z^2+(π*t)^2 := by positivity
  have ch : Continuous (fun ε => scaledChord ε t) := by
    unfold scaledChord
    exact (continuous_const.mul (continuous_sinc.comp (by fun_prop))).pow 2
  have hch := (ch.tendsto 0).comp e.1
  have hs : Tendsto (fun i => 1 + E i*S i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (e.1.mul hS)
  have den : Tendsto (fun i => scaledSep (E i) (S i) (X i) (Z i) t)
      l (𝓝 (x^2+z^2+(π*t)^2)) := by
    have q := ((hX.pow 2).add (hZ.pow 2)).add
      ((((tendsto_const_nhds (x := (4:ℝ))).mul hs).mul (hs.add (e.1.mul hX))).mul hch)
    simpa [scaledSep, Function.comp_def, scaledChord, show 4 * (π/2*t)^2 = (π*t)^2 by ring] using q
  have hn : Tendsto (fun i => resNum (E i) a b v u w t) l (𝓝 (π*(a*u+b*w))) := by
    have c : Continuous (fun ε => resNum ε a b v u w t) := by unfold resNum chord; fun_prop
    simpa [resNum, chord, Function.comp_def] using (c.tendsto 0).comp e.1
  have hh : Tendsto (fun i => resHalf (E i) (S i) (X i) (Z i) v u w t) l (𝓝 (x*u+z*w)) := by
    have hr := ((hs.add (e.1.mul hX)).const_mul v).add (hs.mul_const (v+u))
    simpa [resHalf, Function.comp_def] using
      ((hX.mul_const u).add (hZ.mul_const w)).add (((e.1.const_mul 2).mul hr).mul hch)
  have main := rescale_limit_moving hE hS hX hZ (tendsto_const_nhds (x := a))
    (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := t)) hd
  apply ((hn.div (den.mul den.sqrt) (mul_pos dp (sqrt_pos.mpr dp)).ne').sub
    (main.mul ((hh.const_mul 3).div den dp.ne'))).congr'
  filter_upwards [e.2] with i he
  exact (variation_rescale he (S i) a b (X i) (Z i) v u w t).symm

theorem variation_moving {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {E S X Z : ι → ℝ} {s x z a b v u w : ℝ}
    (hE : Tendsto E l (𝓝[>] 0)) (hS : Tendsto S l (𝓝 s))
    (hX : Tendsto X l (𝓝 x)) (hZ : Tendsto Z l (𝓝 z))
    (hab : a^2+b^2 ≤ 1) (hd : 0 < x^2+z^2) :
    Tendsto (fun i => diffForce (E i) (1+E i*S i) a b (X i) (Z i) v u w) l
      (𝓝 ((a*u+b*w)/(x^2+z^2) - 2*(a*x+b*z)*(x*u+z*w)/(x^2+z^2)^2)) := by
  have e := tendsto_nhdsWithin_iff.mp hE
  have rs : Tendsto (fun i => 1 + E i*S i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (e.1.mul hS)
  have rt : Tendsto (fun i => 1 + E i*S i + E i*X i) l (𝓝 1) := by
    simpa using rs.add (e.1.mul hX)
  let d := (x^2+z^2)/2
  have hd' : 0 < d := half_pos hd
  let L := max |v| (max (|u| / √d) (|w| / √d))
  have hv : |v| ≤ L := le_max_left _ _
  have hL := (abs_nonneg v).trans hv
  have hu : |u| ≤ L * √d := (div_le_iff₀ (sqrt_pos.mpr hd')).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have hw : |w| ≤ L * √d := (div_le_iff₀ (sqrt_pos.mpr hd')).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  let G := fun i => variation (E i) (1+E i*S i) a b (X i) (Z i) v u w
  let F := fun i t => E i * (Ioc (0:ℝ) 1).indicator (G i) (E i*t)
  rw [← limit_variation_integral hd]
  refine Tendsto.congr' (f₁ := fun i => ∫ t in Ioi (0:ℝ), F i t) ?_ ?_
  · filter_upwards [e.2] with i hi
    unfold F G diffForce
    rw [integral_const_mul, ← smul_eq_mul, integral_comp_mul_left_Ioi' _ 0 hi,
      mul_zero, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := F) _ ?_ ?_ ((major_int d).const_mul (46*L)).integrableOn ?_
  · apply Eventually.of_forall
    intro i
    apply Measurable.aestronglyMeasurable
    have hg : Measurable (G i) := by
      unfold G variation component halfSep sep chord
      fun_prop
    exact measurable_const.mul ((hg.indicator measurableSet_Ioc).comp
      (measurable_const.mul measurable_id))
  · filter_upwards [e.2, e.1.eventually (ge_mem_nhds zero_lt_one),
      rs.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
      rt.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
      rs.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num)),
      rt.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num)),
      ((hX.pow 2).add (hZ.pow 2)).eventually (le_mem_nhds (half_lt_self hd))]
      with i hi he' hS hR hS' hR' hD
    have he : 0 < E i := hi
    have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) hL
    apply ae_of_all
    intro t
    change ‖F i t‖ ≤ 46*L * major d t
    have hm := lt_min hd' zero_lt_one
    unfold F
    by_cases ht : E i*t ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem ht, norm_mul, Real.norm_of_nonneg he.le]
      have hc : (E i*t)^2 ≤ chord (E i*t) :=
        pow_le_pow_left₀ ht.1.le (le_sin_mul ht.1.le ht.2) 2
      have hp : 1 ≤ 4*(1+E i*S i)*(1+E i*S i+E i*X i) := by
        linarith only [mul_le_mul hS hR (by norm_num) (by linarith)]
      have hsep : E i^2 * (min d 1 * (1+t^2)) ≤ sep (E i) (1+E i*S i) (X i) (Z i) (E i*t) := by
        unfold sep
        linarith only [mul_le_mul_of_nonneg_left ((min_le_left d 1).trans hD) (sq_nonneg (E i)),
          mul_le_mul_of_nonneg_left (min_le_right d 1) (sq_nonneg (E i*t)),
          hc, mul_le_mul_of_nonneg_right hp ((sq_nonneg _).trans hc)]
      have pos := lt_of_lt_of_le (by positivity) hsep
      apply (mul_le_mul_of_nonneg_left
        (variation_bound he he' hS hS' hR hR' hab pos hv (hu.trans hmul) (hw.trans hmul)) he.le).trans
      unfold major
      rw [← mul_div_assoc, ← div_eq_mul_inv, div_div, ← mul_div_assoc]
      rw [div_le_div_iff₀ pos (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsep (mul_nonneg hL pi_pos.le)]
    · rw [indicator_of_notMem ht, mul_zero, norm_zero]
      unfold major
      positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply (scaled_variation_moving (a := a) (b := b) (v := v) (u := u) (w := w) (t := t)
      hE hS hX hZ hd).congr'
    filter_upwards [e.2, (e.1.mul_const t).eventually (gt_mem_nhds
      (show 0*t < 1 by simp))] with i hi h
    have hmem : E i*t ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hi ht, h.le⟩
    simp only [F, G, indicator_of_mem hmem]
end Dust.Finite
#print axioms Dust.Finite.variation_moving
